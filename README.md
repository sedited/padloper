# padloper

<img src="docs/padloper.jpg" width="400" alt="A Karoo padloper"><br>
<sub><i>Chersobius boulengeri</i></sub>

padloper finds the most expensive work a piece of software can be made to do. It finds costly calls, their states, and loops that
repeat these calls.

To integrate padloper projects bring an adapter for each of their components specifying a list of possible calls and the code to run
them. Padloper then iteratively builds and searches for costly combinations.

padloper uses perf counters to count instructions and requires kernel access for this. To make searches faster, it caches large
states in memory. Use `PADLOPER_HEAP=N` to set a memory limit.
