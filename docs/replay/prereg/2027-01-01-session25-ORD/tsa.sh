#!/usr/bin/env bash
# RFC 3161 time stamps of the pre-registration's hash list (only its SHA-256 digest leaves the machine), verified
# against the repository's pinned roots, as tools/src/bin/stamp.rs does.
# Usage: tsa.sh DIR ROOTS   (DIR holds PREREG-HASHES.txt; ROOTS is the repository's stamps/roots directory)
set -u
[ $# -eq 2 ] || { echo "usage: tsa.sh DIR ROOTS" >&2; exit 2; }
R=$(cd "$2" && pwd) || exit 2
cd "$1" || exit 2
openssl ts -query -sha256 -cert -data PREREG-HASHES.txt -out request.tsq || exit 2
rc=0
for spec in "freetsa https://freetsa.org/tsr freetsa.pem" "digicert http://timestamp.digicert.com digicert-trusted-root-g4.pem" \
            "sectigo http://timestamp.sectigo.com usertrust-rsa.pem"; do
  set -- $spec
  code=$(curl -sS -m 60 -H "Content-Type: application/timestamp-query" --data-binary @request.tsq -o "$1.tsr" -w "%{http_code}" "$2")
  if [ "$code" = 200 ] && openssl ts -verify -in "$1.tsr" -data PREREG-HASHES.txt -CAfile "$R/$3" 2>&1 | grep -q "Verification: OK"; then
    echo "$1: Verification: OK; $(openssl ts -reply -text -in "$1.tsr" | grep '^Time stamp:')"
  else
    echo "$1: FAILED (HTTP $code)"; rc=1
  fi
done
rm -f request.tsq
exit $rc
