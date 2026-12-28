#pragma once
// For functions that the linker leads through the adapter (`=` lines in sources): who pays from here on.
int padloper_into(int call); // a call's number, -1 for the measured call itself; returns who paid until now
int padloper_part();         // who pays now
struct Part { int was; explicit Part(int call) : was{padloper_into(call)} {} ~Part() { padloper_into(was); } };
