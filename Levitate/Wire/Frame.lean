module

public import Init.Data.ByteArray.Lemmas

/-!
# Length-prefixed frames

Both usbmuxd and lockdown carry messages in frames: a fixed-size header that declares the payload
length, then the payload. A `Framing` describes one such format together with its laws. `step`
takes at most one frame off the front of a byte buffer, and `readFrame` pulls bytes from a
stream until `step` succeeds.

The theorems here are what the IO layers rely on:

* `step_encode`: a frame `encode` produced decodes to itself, whatever follows it, and
  `encode_eq_error`: `encode` refuses exactly the payloads `step` would reject.
* `step_append_frame`, `step_append_error`: more bytes never change a decision `step` has made.
* `step_needMore_size`: while `step` asks for more bytes, the buffer is smaller than a header
  plus the largest payload, so an oversized length is rejected from the header alone.
* `readFrame_chunks`: however a stream is split into chunks, `readFrame` returns the frame the
  whole stream starts with and loses no bytes after it.
-/

public section

namespace Levitate.Wire

/-- Why a byte stream is not a valid sequence of frames. -/
inductive FrameError where
  /-- The header declared a total length smaller than the header itself. -/
  | lengthTooSmall (declared : Nat)
  /-- The header declared a payload longer than the framing allows. -/
  | tooLarge (declared max : Nat)
  /-- The header does not start with the format's magic bytes. -/
  | badMagic
  deriving DecidableEq, Repr, Inhabited

/-- A length-prefixed frame format, with the laws its header encoding obeys. `Meta` is whatever
the header carries besides the payload length. -/
structure Framing (Meta : Type) where
  /-- The size of every header, in bytes. -/
  headerSize : Nat
  /-- The longest payload a frame may carry, in bytes. -/
  maxPayload : Nat
  /-- The header for a payload of the given length. -/
  header : Meta → Nat → ByteArray
  /-- Read a header (exactly `headerSize` bytes) into its metadata and payload length. -/
  parseHeader : ByteArray → Except FrameError (Meta × Nat)
  /-- Headers are not empty. -/
  headerSize_pos : 0 < headerSize
  /-- Every header has the declared size. -/
  size_header : ∀ m n, (header m n).size = headerSize
  /-- A header reads back as what it was made from. -/
  parseHeader_header : ∀ m n, n ≤ maxPayload → parseHeader (header m n) = .ok (m, n)
  /-- A header that reads successfully declares a payload within the limit. -/
  le_of_parseHeader : ∀ h m n, parseHeader h = .ok (m, n) → n ≤ maxPayload

/-- The outcome of trying to take one frame off the front of a buffer. -/
inductive Step (Meta : Type) where
  /-- The buffer does not yet hold a whole frame. -/
  | needMore
  /-- A whole frame, and the bytes after it. -/
  | frame (info : Meta) (payload : ByteArray) (rest : ByteArray)

/-- The outcome of reading one frame from a stream. -/
inductive Read (Meta : Type) where
  /-- A whole frame, and the bytes received after it. -/
  | frame (info : Meta) (payload : ByteArray) (rest : ByteArray)
  /-- The stream ended before a whole frame arrived; these bytes were received. -/
  | eof (buffered : ByteArray)

namespace Framing

variable {Meta : Type} (F : Framing Meta)

/-- The bytes of a frame carrying `payload`, or an error if the payload is too long. -/
def encode (m : Meta) (payload : ByteArray) : Except FrameError ByteArray :=
  if payload.size ≤ F.maxPayload then .ok (F.header m payload.size ++ payload)
  else .error (.tooLarge payload.size F.maxPayload)

/-- Take one frame off the front of `buf`, if it holds a whole one. -/
def step (buf : ByteArray) : Except FrameError (Step Meta) :=
  if buf.size < F.headerSize then .ok .needMore
  else match F.parseHeader (buf.extract 0 F.headerSize) with
    | .error e => .error e
    | .ok (m, n) =>
      if buf.size < F.headerSize + n then .ok .needMore
      else .ok (.frame m (buf.extract F.headerSize (F.headerSize + n))
        (buf.extract (F.headerSize + n) buf.size))

/-- While `step` needs more bytes, the buffer is shorter than a header plus the largest
payload. -/
theorem step_needMore_size {buf : ByteArray} (h : F.step buf = .ok .needMore) :
    buf.size < F.headerSize + F.maxPayload := by
  unfold step at h
  split at h
  · omega
  · split at h
    · cases h
    · rename_i m n hp
      have := F.le_of_parseHeader _ _ _ hp
      split at h
      · omega
      · cases h

/-- The bytes after a frame are fewer than the bytes before `step` took it. -/
theorem step_frame_size {buf payload rest : ByteArray} {m : Meta}
    (h : F.step buf = .ok (.frame m payload rest)) : rest.size < buf.size := by
  have := F.headerSize_pos
  unfold step at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        simp only [ByteArray.size_extract]
        omega

/-- Bytes appended after a frame stay after it. -/
theorem step_append_frame {a b payload rest : ByteArray} {m : Meta}
    (h : F.step a = .ok (.frame m payload rest)) :
    F.step (a ++ b) = .ok (.frame m payload (rest ++ b)) := by
  unfold step at h ⊢
  split at h
  · cases h
  · rename_i hsz
    have hhd : (a ++ b).extract 0 F.headerSize = a.extract 0 F.headerSize := by
      rw [ByteArray.extract_append]
      simp only [Nat.zero_sub, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hsz),
        ByteArray.extract_same, ByteArray.append_empty]
    split at h
    · cases h
    · rename_i m' n hp
      split at h
      · cases h
      · rename_i hsz'
        cases h
        have h1 : ¬(a ++ b).size < F.headerSize := by
          simp only [ByteArray.size_append]; omega
        have h2 : ¬(a ++ b).size < F.headerSize + n := by
          simp only [ByteArray.size_append]; omega
        simp only [h1, ↓reduceIte, hhd, hp, h2]
        congr 2
        · have e1 : F.headerSize - a.size = 0 := by omega
          have e2 : F.headerSize + n - a.size = 0 := by omega
          rw [ByteArray.extract_append, e1, e2, ByteArray.extract_same, ByteArray.append_empty]
        · rw [ByteArray.extract_append, ByteArray.size_append]
          have : F.headerSize + n - a.size = 0 := by omega
          rw [this, Nat.add_sub_cancel_left, ByteArray.extract_zero_size]
          congr 1
          ext1
          apply Array.ext
          · simp
          · intro j _ _; simp

/-- Bytes appended after an invalid header do not make it valid. -/
theorem step_append_error {a b : ByteArray} {e : FrameError}
    (h : F.step a = .error e) : F.step (a ++ b) = .error e := by
  unfold step at h ⊢
  split at h
  · cases h
  · rename_i hsz
    have hhd : (a ++ b).extract 0 F.headerSize = a.extract 0 F.headerSize := by
      rw [ByteArray.extract_append]
      simp only [Nat.zero_sub, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hsz),
        ByteArray.extract_same, ByteArray.append_empty]
    have h1 : ¬(a ++ b).size < F.headerSize := by
      simp only [ByteArray.size_append]; omega
    simp only [h1, ↓reduceIte, hhd]
    cases hp : F.parseHeader (a.extract 0 F.headerSize) with
    | error e' => simp only [hp] at h; exact h
    | ok v =>
      obtain ⟨m, n⟩ := v
      simp only [hp] at h
      split at h <;> cases h

/-- An encoded frame decodes to itself, whatever bytes follow it. -/
theorem step_encode {m : Meta} {payload bytes : ByteArray} (rest : ByteArray)
    (h : F.encode m payload = .ok bytes) :
    F.step (bytes ++ rest) = .ok (.frame m payload rest) := by
  unfold encode at h
  split at h
  · rename_i hp
    cases h
    have hframe : F.step (F.header m payload.size ++ payload) = .ok (.frame m payload .empty) := by
      have hs := F.size_header m payload.size
      unfold step
      have h1 : ¬(F.header m payload.size ++ payload).size < F.headerSize := by
        simp only [ByteArray.size_append]; omega
      have hhd : (F.header m payload.size ++ payload).extract 0 F.headerSize =
          F.header m payload.size :=
        ByteArray.extract_append_eq_left hs.symm
      simp only [h1, ↓reduceIte, hhd, F.parseHeader_header _ _ hp]
      have h2 : ¬(F.header m payload.size ++ payload).size < F.headerSize + payload.size := by
        simp only [ByteArray.size_append]; omega
      simp only [h2, ↓reduceIte]
      congr 2
      · exact ByteArray.extract_append_eq_right hs.symm (by rw [hs])
      · ext1
        simp [hs]
    simpa using F.step_append_frame (b := rest) hframe
  · cases h

/-- `encode` rejects exactly the payloads longer than the framing allows. -/
theorem encode_eq_error {m : Meta} {payload : ByteArray} {e : FrameError} :
    F.encode m payload = .error e ↔ F.maxPayload < payload.size ∧
      e = .tooLarge payload.size F.maxPayload := by
  unfold encode
  split
  · simp only [reduceCtorEq, false_iff, not_and]; omega
  · simp only [Except.error.injEq]; constructor
    · intro h; exact ⟨by omega, h.symm⟩
    · intro ⟨_, h⟩; exact h.symm

/-- Read one frame: take it from `buf` if `buf` holds one, otherwise receive more bytes with
`recv` and try again. `recv` returns `none` at the end of the stream; an empty chunk is treated
the same way. -/
def readFrame {m : Type → Type} [Monad m] (recv : m (Option ByteArray)) (buf : ByteArray) :
    m (Except FrameError (Read Meta)) :=
  match _h : F.step buf with
  | .error e => pure (.error e)
  | .ok (.frame info payload rest) => pure (.ok (.frame info payload rest))
  | .ok .needMore => do
    match ← recv with
    | none => pure (.ok (.eof buf))
    | some chunk =>
      if _hc : chunk.size = 0 then pure (.ok (.eof buf))
      else readFrame recv (buf ++ chunk)
termination_by F.headerSize + F.maxPayload - buf.size
decreasing_by
  have := F.step_needMore_size _h
  simp only [ByteArray.size_append]
  omega

/-- `readFrame` on a buffer `step` rejects. -/
theorem readFrame_error {m : Type → Type} [Monad m] {recv : m (Option ByteArray)}
    {buf : ByteArray} {e : FrameError} (h : F.step buf = .error e) :
    F.readFrame recv buf = pure (.error e) := by
  rw [readFrame]; split <;> simp_all

/-- `readFrame` on a buffer that holds a whole frame. -/
theorem readFrame_frame {m : Type → Type} [Monad m] {recv : m (Option ByteArray)}
    {buf payload rest : ByteArray} {info : Meta} (h : F.step buf = .ok (.frame info payload rest)) :
    F.readFrame recv buf = pure (.ok (.frame info payload rest)) := by
  rw [readFrame]; split <;> simp_all

/-- `readFrame` on a buffer that needs more bytes. -/
theorem readFrame_needMore {m : Type → Type} [Monad m] {recv : m (Option ByteArray)}
    {buf : ByteArray} (h : F.step buf = .ok .needMore) :
    F.readFrame recv buf = (do
      match ← recv with
      | none => pure (.ok (.eof buf))
      | some chunk =>
        if _ : chunk.size = 0 then pure (.ok (.eof buf))
        else F.readFrame recv (buf ++ chunk)) := by
  rw [readFrame]; split <;> first | rfl | simp_all

/-- The bytes of a list of chunks, in order. -/
def concat (chunks : List ByteArray) : ByteArray :=
  chunks.foldr (· ++ ·) .empty

/-- Receive from a list of chunks: the pure model of a stream. -/
def recvList : StateM (List ByteArray) (Option ByteArray) :=
  modifyGet fun
    | [] => (none, [])
    | c :: cs => (some c, cs)

private theorem run_recvList_nil {α : Type} (f : Option ByteArray → StateM (List ByteArray) α) :
    (recvList >>= f).run [] = (f none).run [] := rfl

private theorem run_recvList_cons {α : Type} (f : Option ByteArray → StateM (List ByteArray) α)
    (c : ByteArray) (cs : List ByteArray) :
    (recvList >>= f).run (c :: cs) = (f (some c)).run cs := rfl

/-- However a stream is split into (nonempty) chunks, `readFrame` returns the frame the whole
stream starts with, the error `step` finds in it, or the end of the stream with every byte
received. When it returns a frame, the bytes it hands back after the frame, followed by the
chunks it did not receive, are exactly the bytes after that frame. -/
theorem readFrame_chunks (buf : ByteArray) (chunks : List ByteArray)
    (hne : ∀ c ∈ chunks, c.size ≠ 0) :
    match F.step (buf ++ concat chunks), Id.run ((F.readFrame recvList buf).run chunks) with
    | .error e, (res, _) => res = .error e
    | .ok .needMore, (res, _) => res = .ok (.eof (buf ++ concat chunks))
    | .ok (.frame m p r), (res, left) =>
      ∃ r', res = .ok (.frame m p r') ∧ r' ++ concat left = r := by
  induction chunks generalizing buf with
  | nil =>
    simp only [concat, List.foldr_nil, ByteArray.append_empty]
    cases hs : F.step buf with
    | error e => rw [F.readFrame_error hs]; rfl
    | ok st =>
      cases st with
      | frame info payload rest =>
        rw [F.readFrame_frame hs]
        exact ⟨rest, rfl, ByteArray.append_empty⟩
      | needMore =>
        rw [F.readFrame_needMore hs, run_recvList_nil]
        rfl
  | cons c cs ih =>
    have hc : c.size ≠ 0 := hne c List.mem_cons_self
    have hcs : ∀ c ∈ cs, c.size ≠ 0 := fun c h => hne c (List.mem_cons_of_mem _ h)
    cases hs : F.step buf with
    | error e =>
      rw [F.step_append_error hs, F.readFrame_error hs]; rfl
    | ok st =>
      cases st with
      | frame info payload rest =>
        rw [F.step_append_frame hs, F.readFrame_frame hs]
        exact ⟨rest, rfl, rfl⟩
      | needMore =>
        have hcat : buf ++ concat (c :: cs) = buf ++ c ++ concat cs := by
          simp [concat, ByteArray.append_assoc]
        rw [F.readFrame_needMore hs, run_recvList_cons, hcat]
        simp only [hc]
        exact ih (buf ++ c) hcs

end Framing

end Levitate.Wire
