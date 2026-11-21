set -eu
d=$1
r=$2
s=$3
python3 "$d/packet/packages.py" "$d" &
a=$!
python3 "$d/packet/fallback.py" "$d" "$s" &
b=$!
python3 "$d/packet/extents.py" "$d" "$d/candidate" "$d/extents.json" &
c=$!
python3 "$d/packet/ordinary.py" "$d" "$r" "$d/candidate" "$d/ordinary.json" &
e=$!
python3 "$d/packet/guests.py" "$d" "$r" >"$d/guests.json" &
f=$!
python3 "$d/packet/effects.py" "$d" "$r" >"$d/effects.json" &
g=$!
python3 "$d/packet/matrix.py" "$d" &
k=$!
python3 "$d/packet/debug.py" "$d" "$r"
python3 "$d/packet/direct.py" "$d" "$s"
for pid in "$a" "$b" "$c" "$e" "$f" "$g" "$k"; do wait "$pid";done
