"""Fails if any Autobahn case failed.

NON-STRICT is accepted: it marks invalid UTF-8 detected only once the message or frame ends,
rather than as soon as the bytes arrive, which RFC 6455 allows.
"""

import collections
import json
import sys

PASSING = {"OK", "NON-STRICT", "INFORMATIONAL"}
PASSING_CLOSE = {"OK", "INFORMATIONAL"}

results = json.load(open(sys.argv[1]))["updraft"]
counts = collections.Counter(r["behavior"] for r in results.values())
print(", ".join(f"{n} {behavior}" for behavior, n in sorted(counts.items())))

failed = sorted(
    (case for case, r in results.items()
     if r["behavior"] not in PASSING or r["behaviorClose"] not in PASSING_CLOSE),
    key=lambda case: [int(part) for part in case.split(".")],
)
for case in failed:
    r = results[case]
    print(f"FAIL {case}: {r['behavior']}, close {r['behaviorClose']}")
sys.exit(1 if failed else 0)
