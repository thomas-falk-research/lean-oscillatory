#!/usr/bin/env bash
# Positive and negative controls of verify_reg.py (method version 2), 2026-12-06. Each negative is a fresh copy of the
# stamped test registration "reg" with exactly one change. Expected: positive exit 0; every negative exit 1 with the
# named obligation BAD.
# Usage: verify-reg-controls.sh W ROOTS FOREIGN M  (W holds the stamped test registration "reg"; ROOTS is the pinned
# roots directory; FOREIGN another registration's directory, for its tokens; M this method directory). Relative paths
# are made absolute first, as each case runs from /.
set -u
[ $# -eq 4 ] || { echo "usage: verify-reg-controls.sh W ROOTS FOREIGN M" >&2; exit 2; }
W=$(cd "$1" && pwd); ROOTS=$(cd "$2" && pwd); FOREIGN=$(cd "$3" && pwd); M=$(cd "$4" && pwd)
run() { # name expected-bad-obligations dir [runner]
  local n=$1 want=$2 d=$3 v=${4:-$3/verify_reg.py}
  out=$(cd / && python3 -I "$v" "$d" "$ROOTS" "${REFLOG:-ref-session22.log}" 2>&1); rc=$?
  got=$(printf '%s\n' "$out" | awk '/^BAD/{print $2}' | sort | paste -sd, -)
  if { [ "$want" = none ] && [ $rc = 0 ] && [ -z "$got" ]; } || { [ "$want" != none ] && [ $rc = 1 ] && [ "$got" = "$want" ]; }
  then v=ok; else v=FAIL; fails=$((fails+1)); fi
  printf '%-4s %-48s exit %s  BAD [%s]  expected [%s]\n' "$v" "$n" "$rc" "$got" "$want"
}
fails=0
mk() { rm -rf "$W/$1" && cp -a "$W/reg" "$W/$1"; }
run "P0 stamped registration as made" none "$W/reg"
mk n1; printf '\n' >> "$W/n1/check.py";                             run "N1 a registered script changed" V1 "$W/n1"
mk n2; printf 'x\n' > "$W/n2/notes.txt";                            run "N2 an unlisted file added" V1 "$W/n2"
mk n3; rm "$W/n3/strict.py";                                        run "N3 a registered file removed" V1 "$W/n3"
mk n4; REFLOG=ref-other.log run "N4 reference log named is not registered" V2 "$W/n4"
mk n5; grep -v ' ref-session22.log$' "$W/n5/PREREG-HASHES.txt" > "$W/n5/h" && mv "$W/n5/h" "$W/n5/PREREG-HASHES.txt"; rm "$W/n5/ref-session22.log"
                                                                    run "N5 reference log left out of the list" V2,V4 "$W/n5"
mk n6; printf '\n' >> "$W/n6/check.py"; (cd "$W/n6" && sha256sum $(ls | grep -v -e '^PREREG-HASHES.txt$' -e '\.tsr$' | sort) > PREREG-HASHES.txt)
                                                                    run "N6 script changed and list rewritten to match" V4 "$W/n6"
mk n7; cp "$FOREIGN"/freetsa.tsr "$FOREIGN"/digicert.tsr "$FOREIGN"/sectigo.tsr "$W/n7/"
                                                                    run "N7 tokens of another registration" V4 "$W/n7"
mk n8; rm "$W/n8/sectigo.tsr";                                      run "N8 one token missing" V4 "$W/n8"
mk n9;                                                              run "N9 verifier run from outside the registration" V3 "$W/n9" "$M/verify_reg.py"
mk n10; mkdir "$W/n10/sub"; cp "$W/n10/check.py" "$W/n10/sub/check.py"; run "N10 a subdirectory added" V1 "$W/n10"
mk n11; cp "$W/n11/strict.py" "$W/n11-strict-outside.py"; rm "$W/n11/strict.py"; ln -s "$W/n11-strict-outside.py" "$W/n11/strict.py"
                                                                    run "N11 a registered file replaced by a link (same content)" V1 "$W/n11"
mk n12; printf 'x\n' > "$W/n12/notes.tsr";                          run "N12 an unlisted file named like a token" V1 "$W/n12"
mk n13; sed -n 1p "$W/n13/PREREG-HASHES.txt" >> "$W/n13/PREREG-HASHES.txt"; run "N13 a line of the list repeated" V1,V4 "$W/n13"
mk n14; printf '\n' >> "$W/n14/PREREG-HASHES.txt";                 run "N14 a blank line added to the list" V1,V4 "$W/n14"
echo "verify_reg controls: $((15-fails)) of 15 ok"
[ $fails = 0 ]
