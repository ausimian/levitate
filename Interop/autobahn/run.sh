#!/usr/bin/env bash
# Runs the Autobahn testsuite's fuzzing client against the echo server, and fails if any case
# fails. Cases 12 and 13 test permessage-deflate, which the server does not agree on.
#
# Run from the repository root after `lake build websocket-echo`. Needs Docker and python3.
set -euo pipefail

image=crossbario/autobahn-testsuite@sha256:519915fb568b04c9383f70a1c405ae3ff44ab9e35835b085239c258b6fac3074
work=$(mktemp -d)
# On Linux the container writes the reports as root, so removing them may fail.
trap 'rm -rf "$work" 2>/dev/null || true' EXIT

# On Linux the container shares the host's network; Docker Desktop reaches the host by name.
if [ "$(uname)" = Linux ]; then
  network=(--network host)
  host=127.0.0.1
else
  network=()
  host=host.docker.internal
fi
sed "s/HOST/$host/" Interop/autobahn/fuzzingclient.json > "$work/fuzzingclient.json"

# The server shuts down when its standard input ends: keep it open on a fifo until the run ends.
mkfifo "$work/stdin"
.lake/build/bin/websocket-echo 9001 < "$work/stdin" > "$work/echo.log" &
server=$!
exec 3> "$work/stdin"
for _ in $(seq 100); do
  grep -q '^listening' "$work/echo.log" && break
  sleep 0.1
done
grep -q '^listening' "$work/echo.log" || { echo "the echo server did not start" >&2; exit 1; }

docker run --rm "${network[@]}" -v "$work:/work" -w /work "$image" \
  wstest -m fuzzingclient -s fuzzingclient.json > "$work/wstest.log" 2>&1 \
  || { cat "$work/wstest.log" >&2; exit 1; }

exec 3>&-
wait "$server"

python3 Interop/autobahn/check.py "$work/reports/index.json"
