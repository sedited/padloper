# How the example is compiled and linked. Read by build.sh with SRC as it was given; the example has no other sources.
CXX=${CXX:-clang++}
FLAGS=(-std=c++20 -O2 -gline-tables-only -w)
LIBS=()
