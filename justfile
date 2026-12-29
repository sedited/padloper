[private]
default:
    @just --list --unsorted

[doc('Search the example for expensive calls and for loops')]
[working-directory: 'example']
example:
    python3 ../search/find.py idle --budget 3e10 --out found.json
    python3 ../search/loops.py idle found.json --seconds 30 --out loops.json

[doc('Run the tests')]
test:
    python3 -m unittest discover -s tests

[doc('Run the paired positive/mirror wind-tunnel benchmark (12 pairs x 8 seeds; e.g. --pairs p8)')]
windtunnel *ARGS:
    python3 tests/windtunnel/run.py --parallel 16 --jobs 1 {{ARGS}}
