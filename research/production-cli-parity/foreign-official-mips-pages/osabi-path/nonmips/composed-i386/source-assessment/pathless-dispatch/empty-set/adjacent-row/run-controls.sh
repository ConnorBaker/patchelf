set -eu
export PATH="$SDK/bin:$PATH" LEAN_PATH="$PWD/run:$LOWER"
python3 prepare.py
python3 exercise.py
