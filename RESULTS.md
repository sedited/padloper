# Reading the results

Costs are instructions of the component alone, in one thread. What an adapter does around its calls is not counted.

## find.py
```
Add                       93,201,400  saved      61,004,112  NEW HIGH
        with 3 seeds 93,201,400 to 93,377,019; the program costs 4,120 bytes; 0.031 s (median of 5: 0.031), 2.1e+05 cache misses, ...
Add                       97,800,512  in one step: Add 93,201,400, Sort 4,599,112
```
- The first number is the cost of one call, the most expensive that was found. `saved` is the most that a saved program has for it. `NEW HIGH`
  means that the new one is at least a quarter more expensive.
- `in one step` is the call together with all calls that the component makes inside it, and what each of these cost. One call can have
  several such lines, one for each part that can be the most expensive.
- Every find ran again with two other seeds. The number is the smallest of the three. A line `does not count` names a call that was expensive
  with one seed only.
- `NAME N  known M  not confirmed` stands behind the finds of a search that `rounds.py` started. N isn't clearly more expensive than the M that its
  memory has for the same target, so it was neither confirmed nor made shorter, and it isn't stored. In the file these are in `unconfirmed`.
- `the program costs` is the price of everything that has to be sent, the way to the state included.
- `NAME N by time M the slowest` is a second find for the same call: not the most instructions, but the longest estimated time. The estimate is the
  instructions of the call, those of the kernel for it and a price for each cache miss (`search/price.json`). It is listed only from 1e8 up, or from
  twice the largest estimate of all other finds if that is less, and if it is more than a quarter above the estimate of every other find of the same
  call and part, and of the part alone, because misses are never the same twice. The search does not look for such finds, it keeps the slowest of what
  it tries anyway.
- `the wait in 64 steps of 60 s: M; the component by itself in between N, at most K in one step` stands below an expensive find whose program lets
  time go by in one jump. It ran again with the same wait in small steps, and after each the component did what it does by itself (`pass` of the
  adapter). M is the call then. If M stays, the jump does not matter. If M falls but K is as large as the find, the work still comes at once, only
  earlier. If both are small, the find needs the jump. K counts everything the component does in that step, not one call. If N is 0, the adapter
  has nothing that the component does by itself, and the run says nothing about what other calls would have done in between. The steps are equally
  long; if a program waits several times, only N is known. In the file it is `in_small_steps`; nothing is ranked by it.
- `after CALL, which nobody outside can bring about`: a second find for the same call, more than a tenth more expensive than without CALL in front. In the file it has
  `operator` and, in `a`, that call. It counts for nothing in the search, but `loops.py` begins with it too. Each was run without these calls as well: if it costs about as much then
  and is accepted in the same way, it is listed without them, as an ordinary find.
- Times and cache misses come from runs at the end. `THE MACHINE WAS LOADED` means that they are too high; instructions are not affected.
- With `--places` the finds come a second time, grouped by cause. Two finds have the same cause if at least half of their work is in the
  same functions. The number of causes says more about a search than its most expensive find.
- `most heap at once in one call`, if the worker tells it: for each call the execution with the largest peak of the heap in the programs that were
  measured at the end, sorted by size, with what its program takes of `sent`. No program was tried for it, so a program nobody
  looked for may need far more. A peak may hold memory of the adapter, for example a database that it gives the component to write to: look what it is made of before it is called the component's. In the file it is `peaks`, and the memory keeps it with the find of that program. Nothing is ranked by it.
- The `phases:` line in the log lists wall seconds, instructions and runs for each phase. `STARVED:` names any entered phase that got no
  runs because its budget ran out, its requests did not fit, or what was left was too little to begin.

The file of `--out` has the same with the programs: in `results`, `target` is `call:NAME` for a call alone, `step:NAME` for one with
everything inside and `time:NAME` for the slowest by estimate. `claim` always counts instructions, `estimate` the estimated time in instructions;
the `seeds` of a `time:NAME` are estimates. While a search runs, the most expensive calls so far are in `FILE.part`, not yet confirmed.

With `--from FILES` a search also begins with what others found: results of `find.py`, `loops.py` or `wake.py`, saved programs, or files of a memory, of components whose workers are built beside this one, and evaluates any `woken` entries for this component once to seed combine and finish. States are carried over where a call of this component has the arguments of theirs. What their programs make for an argument of this one is tried in every call, a little of it first, then as much as a run may cost, the most work for each unit sent first. If one value reaches a limit and leaves room under others, that room is filled with other values, as long as their costs add up. With a memory file of this component itself among the files, the values are also put in front of the programs that it knows already: first two cheap ones for each set of calls that takes the same values, in the cheapest programs, which shows how each part answers to a denser and larger value, then the others where that promises most. The log says how many programs were left out for lack of money. Making and trying values, values in front of known programs, and states each get a tenth of the budget, so 0.3 of it together at most, and three times as much in a job of the kind `carry` of `rounds.py`; a run that has begun may go a little beyond its share. The lines with `carried`, `values` and `programs known` in the log say what came of it.

A search finds what it finds: other seeds bring other things. That nothing was found does not show that nothing is there.

## loops.py
```
most work per byte
  client Add       12,400 per byte   3.1% busy     1,240,000 per round     100 bytes ... 0.0 s wait    8,000 bytes setup
```
There are two lists, one by work for each unit sent, one by work in a second. For a call each has the best loop, and a second one if a
saved loop (`from a saved loop or program`) and one from this run are both good.
- `after calls that nobody outside can bring about`: two more lists, shown only if they have a loop. What stands in front of these loops has calls that only the operator
  can make, or settings (`after 1 Open`, `with the setting Size`), and without them the loop would cost at least a tenth less. That is told from about 30 rounds:
  an effect that wears off later is not noticed, so such a loop may turn out to need none. They are never part of a round, and the search does not make
  more of them than the program that it began with. If a loop is refused without them, they stay, whatever it costs. `setup` says how many there are: one is usual, thousands are not. Such loops never push an ordinary one aside, here or in
  the memory (`settings`, `setup_settings`), and one is listed only if it is more than a tenth above the best ordinary loop of the same call and trigger.
- First comes who can keep the loop going: a trigger of the schema, or the word of a price if the rounds pay it. With `, refused` behind it the component
  refuses rounds of the loop: it costs so much only as long as somebody hands in what is refused. Such loops come last, and only if they are
  better than the best of the same call that is not refused.
- `per round` is what one round costs and what has to be sent for it. `setup` is what is sent once, before the first round.
- `busy` is the share of the time that the component works. A round takes the time that goes by in it, plus what is sent at the `speed` of
  the schema, plus its instructions at 3,000 million a second, but at least the time that lies between two calls of a rare trigger. These
  speeds are assumptions, not measured.
- `N after CALL` says what is left of the load after this call: it stays there, or so much has to be sent to bring it back. Behind it is
  the mean with such a call in between.
- `mean of N rounds with the setup, not at its end`: the loop may use up what its setup built. How long it goes on is not known.
- `estimated time` is what a round costs with its kernel instructions and cache misses, in instructions (see `price.json`): the lowest of the confirming runs, and behind it
  the one in the middle. `busy` beside it counts 13,300 million of them a second. It decides nothing. The `out` file and the memory keep `ins`, `kins` and
  `l2` apart, and a memory is read with the price of the day.
  It can be several times too high for a loop whose data stays in the shared cache: what is counted are misses of a core's own cache, and each has the
  same price, whether the data then comes from the shared cache or from memory. Only a measured time can tell the two apart.
- `size N doubled x0.7`: with this number doubled the value is 0.7 times as high, whatever call costs most then.
- Before loops are confirmed (`grow`), the best ones found so far and those of the memory are made larger with short runs, one number of repeats at a
  time, also of steps that ran once, as long as each step gains more than a tenth. What is confirmed is the largest one that the time for it allows;
  a larger one still is handed on as open. If another call costs most in it, it counts for that call.
- An open loop of a memory that could not be judged, because time, money or memory ran out, is handed on as open. `tried_s` is the longest turn of its own that it was given and that didn't confirm it;
  it gets another one only when that would be clearly longer. `ended_s` is 0 if that turn ran out, otherwise the seconds after which it ended by itself, for instance because the memory was full. A new build of the worker forgets both.
  A loop that came out cheaper than the first estimate said is closed only if its proof ran to full length (3,840 rounds, rounds in a round count as such) or to where the cost settles or falls, or if the loop ended by itself before. If there was only time for the short
  proof, the lower value stands among the results and the estimate stays open beside it: large first rounds can hide what the later ones cost.
  It also stays open if the later half of a full proof still costs what the estimate said, unless the loop uses up a level that was filled in front of it.
- `most heap at once in one call`, if the worker tells it: the largest peak while the loops were confirmed. It may come from the last of all these rounds or from what was sent before them, so both stand beside it:
  `within 240 rounds of 100 bytes and 2,000 before them, 26,000 in all`. Compare by that sum, not by a round; the lines are sorted by the size of the peak alone.
- **An empty list of heap does not say that there is nothing.** These lists only tell of programs and loops that were kept for their instructions. A call that keeps 64 KiB for a message of 100 bytes and a few hundred instructions stays below 10 instructions for each byte, so its loop is dropped here before anyone looks at its heap. `heap_search.py` looks for such calls.
- `what loops leave on the heap`, if the worker tells it. First come loops that grow, sorted by what the component made in a round and is still there, with what a round takes of
  `sent`; beside it what the adapter made inside a measured call and marked as its own, and what was made outside the measured calls. A result that a call hands back counts as the component's as long as it is there, so an adapter that
  keeps results makes a call look growing. What was made outside may be a store of the
  adapter or something that it made and the component keeps; that isn't told apart. A loop where only that rises is listed after the others with both numbers, as `stays`.

  To see who made what, the last phase (`held`) runs confirmed loops again in `worker_full`. It has the time that the others left, at most the 3% of the whole that the measurements may take, and nothing in the search depends on it.
  `rounds.py` keeps its seconds apart (`heap_seconds`) and doesn't count them when it gives out turns. First come loops whose heap rose by 100 bytes a round or more over the whole confirming run, in one jump or in many steps, those first that leave most for what the look costs: 300 rounds, or as many as the confirming run had,
  and if the component made what stays, 300 more with four rounds in one, or with a quarter of the repeats if that would cost too much. Then what grows or isn't decided runs for 3,000 rounds or more, at most 30,000. Last, if there is time,
  loops whose heap did not rise at all run for 30,000 or 3,000 rounds: a list that doubles its room may not have done so in the confirming run. Those without a turn are counted at the end of the list.
  No such run may take more heap than the largest run of the search before it (or 100 MB), so one that leaves very much ends after fewer rounds.
  The bytes of the component are split in two: jumps, rounds that leave more than eight times as much as the middle one of those that leave anything, and what rises steadily beside them. Where less than eight rounds of the last half leave something, all of it counts as jumps.
  If the heap falls after a high start and nothing goes on by that count, it is counted again from the lowest point after the start, as long as that lies in the first half.
  Each part is judged by itself, and growth by one of them is enough. Steady: the last half of the run, or its last quarter if that leaves less. Jumps: the bytes from one to the next, and the round by which the next is due, which follows from the ones before.
  - `grows by N bytes a round`: one of the parts goes on at two sizes, over at least 300 rounds, its last rise isn't overdue, what stays at least in the last third is more than in the first, and no level of the schema with a greatest value rises any more.
    What goes on in jumps alone is called that only after the long run, until then it is `grows so far`.
    `seen for 300, 1,200 and 3,000 rounds` says how far that was looked at; four rounds in one count as four. `(N steadily, the rest in jumps)` stands there if both parts go on. `grows so far` means fewer rounds or one size. `not longer for lack of time`: the long run didn't fit, it had as many rounds as did, or none if
    that was less than twice what had been seen; a later job with more time goes on from there. At a quarter of the size the bytes a round count by what was really sent. `by the round, not by the call`: four rounds in one left as much as one did, so it doesn't
    depend on how much a round does. A loop that is too
    expensive for all the rounds in that time runs as many as fit, and again in a later job only if that has time for at least twice as many.
  - `in jumps, the last one of N bytes in round M, the next due by round K`: something that gets its room in large pieces, like a list that doubles. The longest look goes on until just after the round of such a jump, if the time allows it: if it
    comes the loop grows, as far as was looked. `most of it in one jump` names the last large jump of a loop that grows steadily.
  - `undecided: no jump since round N, one was due by round M`, or `nothing since round N, more was due`: the next rise did not come, or what rose was given back. It may be full.
  - `undecided: ... and seen for only N rounds`: it goes on in jumps, but was seen for fewer than 300 rounds.
  - `undecided: one jump of N bytes ...`: one large jump and nothing since. Something that is full looks like that, and so does a list that doubles again only after many more rounds; the line says how much a round that would be at most.
  - `undecided: left N bytes a round at first and still leaves M`: the last quarter left less than half of the one before it, or each of the last three at least 15% less than the one before, as a store does that random keys fill. Something got full, or gets full more and more slowly, and beside it something may go on.
  - `undecided: N bytes a round ..., but ...`: the look was shorter than the run that confirmed the loop, and that one saw the heap stand still, or rise by less than half as much at its end. A few rounds say who made what stays, but not whether that goes on.
  - `undecided: in the N rounds that confirmed the loop the heap went on rising ..., but seen for M it left nothing more at the end`: the two don't fit together, and there was no time for a longer look.
  - `still filling NAME, at V of MAX after N rounds`: a level of the schema with a greatest value rose in the last third as well. That may be all there is to it. If it got to its greatest value in that time, the line says so. The loop runs
    until that level would have been full for a while; once the level stands still the ordinary rule decides, and if the loop leaves something even then it grows (`with NAME standing still`).
    Levels without a greatest value aren't looked at.
  - `rises with NAME by N bytes a round`: as `grows`, but a level with a greatest value still rises that no look can see full: the line says how far it is and after how many rounds it would be full. It may be a pool that fills up, and it
    may be a leak beside something that only counts; that isn't told apart, so it is not called growing. It stands among the loops that grow, sorted by its bytes a round like them.
  - `stops at N rounds ..., seen for M rounds`: it grew at first and was full after about N rounds. That is said only if nothing rose for twice as long as the next rise would have taken, and in looks below 3,000 rounds for as long as it had risen, and not if an earlier pause was nearly as long; otherwise it is
    `undecided`. `leaves less than 100 bytes a round in a longer look`: what is left of it is too little to be listed.
  - `not looked at yet`: no turn, so nothing is known; the next run with the same memory or file looks at them first in this phase.
  - `not looked at, or not for longer: what stands in front of them, or one round, needs more heap than a job had`: the look ended at its limit of heap before a round was over. `heap_short_of` is that limit; they get another look in a job whose limit is clearly higher.
    `... needs more instructions than a look had` is the same for instructions, with `heap_short_of_ins`: another look comes when it can have clearly more.

  **Growth is a lead, not a proof.** A list with a limit that is reached only after more rounds than were run looks just like one without, and so does something that is thrown away later, by time or by another call. A cache that has no level
  in the schema looks like growth as far as the look went. Whoever reads it has to look in the code what ends it. Growth can also be hidden: if the component frees memory that was never counted, because something else allocated it,
  the heap seems to fall by as much. What takes less than 100 bytes a round is not listed as growing, however long it goes on.
  The log line `confirmed loops whose heap rose` says how many ran again, how many had no turn and what it cost. The result stays with the loop (`heap_...`) until the worker changes. If some of what the worker says about the heap can't be read, it
  is left out and the log says so once.
- `found but not confirmed in time`: these are no results. A further run with the same `--out`, or more `--seconds`, begins with them.
- The `phases:` line lists time (`s` for wall seconds on outer phases `wake`, `mix`, `groups`, `search`, `grow`, `prove`, `restart`, `polish`, `shake`, `measure`, `held`; `ps` for process seconds on search work slots `saved`, `unfold`, `known`, `carry`, `judge`, `cycles`, `wind`, `late`, `comb`, `climb`), instructions and runs, with `STARVED:` if an entered phase got no runs because time ran out or requests were rejected.

One run is a start. The best loops come from giving results to further runs, also with other seeds.
With `--budget INSTRUCTIONS` a run ends its phases by what all processes have spent, so that it finds about the same on a busy machine, and `--seconds` is only the most time that it may take. The seconds in its log are then what this work takes at an ordinary speed.

## wake.py
Looks for short prefixes and coupled arguments that make dormant calls run when they are skipped alone, or when the call that ends a program is refused with them: `wake.py COMPONENT [RESULTS...] --out FILE`.
Calls already covered by earlier results or memory at or above `--from-cost` are skipped without probing. Its `--out` file holds `woken`
entries (each with `call`, `cost`, `program`, and any coupled `moving` arguments) that `find.py --from`, `loops.py` and `rounds.py` read directly.

## replay.py
It runs the saved programs and compares each cost with the saved one.

| | |
|---|---|
| `same` | within the limits below |
| `SLOWER` | more than a quarter more expensive, and above 5,000 instructions |
| `cheaper` | more than a fifth cheaper, if it was above 5,000 |
| `layout` | it differs, but with one of the seeds 0, 1 and 2 the saved cost comes back: only things in memory lie elsewhere. It counts as the same |
| `ERROR` | the program did not run to its end |

Without names it runs only the components whose worker or saved programs changed since their last clean replay, with `--every` all. It ends
with an error number if something is `SLOWER` or `ERROR`. `--record` stores the new costs, except for `layout`. No finding means only that
the saved programs did not get more expensive.

**`--take RESULTS...`** puts what is worth saving from results of both searches on a branch of its own. The project has to be in a git
repository, without uncommitted changes in the saved programs. Every candidate is measured again. It takes
- a loop that is at least 10% better than the saved one of its call, or better at all if it is the best of its component; for a call
  without a saved one, if it comes within 10% of the best;
- a program for a call that costs a quarter more than in every saved one, from 100,000 instructions up;
- a whole program that costs 10% more for each unit sent than every loop and every saved program.

Loops and programs with calls in front that nobody outside can bring about are taken beside the others, never in their place. It leaves out loops from programs that were written by hand, loops that do not stay steady, and programs that need more than a week of
rare calls or more than a day without anything else. What they replace is taken out. The branch is not merged: read it, replay it, then
merge it.

## heap_search.py
```
python3 padloper/search/heap_search.py NAME [MEMORY.jsonl] [--kept FILE] --adapter FOLDER --seconds 600 --jobs 7 --out FILE

what stays on the heap, by bytes for each one sent
         655.4 for each byte:  Keep          grows by 65,544 bytes a round that the component made, for 100 bytes, seen for 300, 1,200 and 3,000 rounds; ...: Keep; 8 forms leave as much, looked at 1; also in 9 pairs that leave at most 0 bytes a round more than their calls alone
most heap at once in one call, by bytes for each one sent
  High              67,112,936 bytes, 671,129 for each byte, in a program of 100 bytes: High
555 programs: 249 without growth, 306 rise or have no answer, 12 of them in two parts, what the component makes and what is made outside, each with its own state
        306 explained by its calls alone, at most 0 bytes a round more (the largest, in bytes: Keep, Keep 131,088)
         10 ends within 3,000 rounds at most (the largest, in bytes: Add 500)
          2 told in a line of its own (the largest, in bytes: Keep 65,544)
```
A sweep for heap, whatever it costs in instructions. The worker has to give `loop.held` and worker_full `loop.made` (FORMAT.md), otherwise it says so and ends.
- **What is tried**: every call alone, each time with new objects and with the same ones, once and 32 times in a round, with the lowest, the highest and some numbers in between, every option, and lists of one and of the greatest length;
  then every ordered pair of calls, also of a call with itself: both in every round, the first one only once before the rounds, or the second one 32 times. Calls that don't run alone come again behind the states of the memory where one of them makes them run, and the rest follows there too.
  A call that isn't made in the state it meets is tried once more with each of the waits that the schema names, as a loop with that `pass`. Calls that nobody outside can bring about are left out, and counted. Arguments are changed one at a time, not in combinations, and a pair is tried behind one state only. What takes three steps or more is found only behind a saved state. A search that begins from nothing first tries calls alone and pairs in their plainest form, for a tenth of its time; `--first` does only that.
- **What counts**: growth from 100 bytes a round, whatever the round takes of what is sent; a peak from 1 MB, and more than twice what its whole program sends, because reading a message takes room for it once more, and a list that doubles for twice as much.
- **Two parts**: what the component makes and what is made outside the measured calls are two parts of a program if both grow. Each is looked at, compared, told and ended for itself, `(outside)` in the sums is the second one. A part that begins to grow only in a longer look is taken up then.
- **The looks**: the first one runs 60 rounds (10 of those with 32 calls in one) and goes by the whole heap. So a leak isn't seen if it begins later, or if something else is given back at the same rate in the same rounds. What rises runs again in worker_full, which says who made it, then for 300 rounds, and then as long as a loop's heap is looked at (see loops.py); the words are the same.
  Where the memory or the time doesn't allow 300 rounds, as many as fit are run, and growth is what leaves as much in the later half: `grows so far`. `leaves N bytes a round, so much that only K rounds fitted`: too few to say that. What the memory ended is never said to end.
  Fewer than 8 rounds never show that something ends, or that a pair is explained by its calls. `(by whom isn't known)`: too dear to be asked at first, a look asks for both parts.
  `no answer` has its reason: the instructions, the memory, or a call that isn't made in the state it meets. A call too expensive for the first look gets one with more instructions. `calls of which no program alone ran 8 rounds` names those of which nothing is known.
- **One line for each form of a call that leaves something clearly different**, four times as much or as little, the largest first. Forms in between are named in the line with their bytes, and whether they were looked at. `N forms leave as much, looked at 1`: within 100 bytes or half a percent, made by the same side (component, adapter or outside the measured calls), which doesn't say that it is the same place in the code, or that each of them goes on.
  The largest form that was looked at heads the line; what the others leave is from the first look if they weren't looked at. A line that isn't decided takes no place from one that grows. What grows behind a setting, or behind a call of an operator, has lines of its own.
- **Pairs** are compared with each of their calls alone, with the same arguments and over the same rounds. What lies between the larger of the two and both together, give or take 100 bytes a round, is explained: `also in N pairs that leave at most M bytes a round more than their calls alone`. `some of them less than both together, by K at most`: there the two calls take something from each other. Everything else has its own line, which says what each call leaves alone and how much stays beyond that.
  A call explains a pair only if its own growth goes on. If it ends, the pair gets a look of its own.
- **What waits** is in groups: forms of the same calls, the same side and the same size. One that goes on is enough for the line, and the others are done with it. One that ends, or stays undecided, says nothing of the others: they wait on, those with another argument first. Each call and pair has one look before any has a second, what leaves most beyond its calls first.
  Pairs with a call that isn't decided alone are counted in its line (`N pairs with it aren't decided either`), unless they leave more than both alone: those are looked at until what fills should be full.
- Behind a state worker_full makes the state itself, so that it knows who made each piece in it. If a worker leaves `loop.made` out behind states, a look runs the whole program from the beginning instead.
- A peak is the component's own if worker_full gives `own_peak`, and then the smaller one of that and of the whole peak of the same execution. Without it the line says `may hold memory of the adapter` and stands below those. `only the first time, later N`: when the call was made once more the peak was less than half as high.
- `one jump and nothing since`: the heap stepped up once. A store that gets full within a round or two looks like this, and a list that doubles much later too.
- `may be kept: made outside the measured calls`: objects that the adapter made and that are still there, more with every round. Either the component keeps what it was given or the adapter does, this isn't told apart, so they aren't ranked. Calls where making the objects alone leaves at least half as much (`objects`) are only named.
- **The sums** at the end have every program: without growth, or exactly one state if it rises or has no answer, each state with its number and the largest in it by name. The peaks have their own. `THE SUM DOESN'T COME OUT` would be a fault of the search.

With `--share NAME[=FOLDER]...` the pairs are shared out among components with the same calls, and `--others` goes on with the pairs of the others.
With `--kept FILE` a search goes on from what the file has and writes it again; `rounds.py` keeps one for each component in `heap/` beside the memories, and no other job reads it. The plain forms of all pairs come before the further ones, and `calls whose pairs ... had no turn yet` names those that are left. What had no turn or waits for a longer look comes first the next time, by bytes for each one sent, and nothing is asked twice but what was running when the time was up. After a change of the worker the programs of the lines are asked again.
The first line of the file (`"what":"sweep"`) has how far the sweep got and the states, and in `brief` how many short lines follow; the last one (`"what":"waiting"`), by far the longest, all that waits: the groups, each with all its forms.
Every program in it is whole, so it stays the same whatever is learned later: `book` has each step and each word once, and `groups` and `high` are tables whose entries are their numbers. `tried` has a fingerprint of the steps of every program that ran, by state and first call. After new numbers were learned every part of the sweep is gone through again, and only what has no fingerprint yet runs. Each other one (`"what":"heap"`) is a find and has
- `list`: `stays`, `free` (rounds that send nothing), `peaks` or `outside`; `key`: the worker that it belongs to;
- `call`: the calls of a round joined by `, `, for a peak the one call; `how`: the forms of the calls in words; `standing`: the settings in front of it, and whether an operator has to do something;
- `program`: whole, with its `loop` for what stays; `behind`: the number of the memory's state that it begins with (0: none), and `front`, how many of its steps are that state;
- `heap`: the bytes that stay from a round, or those of the peak; `each`: the same for one call; `sent`: what a round sends, for a peak the whole program; `rate`: `heap` for each one sent; `rounds`: for how many it was seen, for a peak the round in which it came;
- `part`, only for what stays: whether it is what the `component` made or what was made `outside`; `word`, in all lists by the same rule: `grows`, `grows so far` and `rises` are growth, all others are undecided, and a step in the last round alone is neither; `confirmed` and `later`, only in `peaks`: whether it is the component's own, and the peak of the same call once more;
- `alone` and `beyond`, only for pairs: what each call leaves alone, and what stays beyond both; `also`: the pairs that it explains, each with the bytes more and the bytes less than both together; `beside`: the undecided pairs with it, each with its bytes; `alike`, `others` and `forms`: how many forms leave as much or about as much, and some of them by name.

## rounds.py
For runs of hours. It does several jobs at a time: `search` is an ordinary `find.py` with a new seed (passing any `woken` entries in memory via `--from`), `wake` runs `wake.py` once per worker build after the first `search` to wake dormant calls without taxing `search`, `forms` looks for expensive arguments of
single calls, `pairs` tries what one call changes for another in a full state, `waiting` runs what was too expensive when it came up, `loops`
is a `loops.py` that starts from the finds, `woken` entries and loops of the memory. Every kind is tried once for each component, first the ones that gave most for
their time in others, then the next job is of the kind with the most gain for its time since it last gained, where one more doubling is hoped for: what brings nothing comes less and less often. If it is
stopped, only the running jobs are lost: with the same `--log` it goes on. A job that ended with an error or took more than an hour is `FAILED`; what its search had found by then goes to the memory as `later`, to be confirmed by a job of the kind `waiting`. `--show` prints what it
found, when, and any `starved phases:` reported by jobs. With `--memory` it ends with what the memories of all components say about the heap, if their workers tell it: the ten largest peaks, each with its call, and the
ten loops that leave most on the heap in every round, then those that still fill something, with how many more there are and how many were not looked at yet. If the plan has the kind `heap`, every component then has a line on its search for heap: how its programs ended, what waits, or that it was never swept or failed, and below the largest of what was found. A run prints the same at its end.
`left out` in the line of a job names what did not enter the memory, or left it: programs of 20,000 characters and more (`too long`, with the
highest cost among them), which stay only if they cost at least a quarter more than what is known, and only up to 10,000,000 characters for all of a component together;
finds below 1e5, or below a thousandth of the most expensive call if that costs less than 1e8 (`too cheap`); `states too long`; and finds that stood beside
others and had to go, because another one with the same cause costs about as much or more, or because there were too many (`set aside before`).

The gain of a job is in doublings: a find or a loop that is twice as expensive as the best one before it counts 1. The first loop of a call
in a list (for each unit sent, in a second) counts 1 as well, but not if it only comes from a saved one. Less than 10% more counts nothing,
nor does a loop below 10 instructions for each unit or half of the time.
A new cause counts 10 more: a find from 1e8 up with at least half of its work at other places in the code than every known find
(`causes` in the log, `--show` lists them). If the most expensive call that is known of a component costs less than 1e8, a tenth of its cost is the limit instead,
for causes and for gains. Every find above the limit that enters the memory is run once more to see where its work is done, whatever job it comes from; cheaper ones are not.
What finds and loops say about the heap is kept in the memory with them, but counts nowhere: not for a gain, a place or the length of a line.
Loops take `--loop-share` of the time of a component, a quarter without it: a job of them is as long as all before it together, from two
to thirty minutes, and the next one comes when the other jobs have made up for it. One comes early if a loop that is not confirmed yet would be the best, or if nothing else is left to do.

`--processes` and `--gb` are for all jobs together, without them all processors and most of the free memory. `--jobs` is the most for one job.
A job starts only if the memory is there that earlier jobs of its component took. One that would need more than all jobs together may take starts with one process when nothing else runs. If the kernel took a process of it away, the next ones of
its kind have half as many processes.

A kind of job rests for a component once more than half of its time there, and at least 5 minutes, brought no gain, after two jobs if it draws
at random; an ordinary search, from which all others begin, has 20 minutes. Its time goes to what still gives. It wakes for one more job when
there is something new for it: for `pairs` a new state, for `loops` a gain of another kind, new `woken` calls from `wake`, or a loop that waits, would be the best and hasn't had a turn of ten minutes yet, for
`carry` a gain or new `woken` entries, not of a loop, in a component whose states or values fit this one, for all a new build of the worker. A kind that failed three times in a row is left out. When all kinds
rest for all components the run ends before `--hours` and says what each component brought last, what rests, and the last error. `N loops wait for a turn longer than X s` are loops in the memory that would be the best, but no turn so far was long enough to confirm them: `loops.py --confirm` with more `--seconds` tries them again. If the turn ended by itself, the line says so instead: more time alone won't help. The log
decides this: a run with the same `--log` ends at once, a new log begins again. A rest does not show that nothing is left: rare finds come
late, mostly in large components.

What one component finds (including `woken` entries of makers) is tried in the others by jobs of the kind `carry`: a `find.py` that begins with the most expensive states and with everything new that is made for arguments of its component, from all files of the memory whose workers are built beside its own, and that leaves out most of an ordinary search. There is one when others have found something new. A component that takes values of others gets one, too, when it has found expensive programs of its own since the last one: then all known values are tried again, in front of these programs. The densest values are measured at a larger size, and what promises most at the largest that limits allow goes large first; before that every single change of one argument in the program that makes it is tried where the value is used, because its own component hardly sees how the cost grows there. Finds that came from such a job don't call for the next one. What was given counts as tried only if the job ended well.

Jobs of the kind `compared` look for numbers that only work close to a value that the code compares them with: a `find.py --compared` that begins with such numbers in place of programs drawn at random, and that leaves out the rest of an ordinary search. The first one builds `worker_cmp` in the folder of the component; if that can't be done, or the folder is not up to date, the kind is left out like any other that keeps failing. A number without which a program doesn't get to a new place in the code, and that no usual number (the lowest, the next, the highest) can stand in for, is learned: the memory keeps it with its call and argument (`value`), and all later jobs of the component offer the four newest of each argument beside the limits of the schema. The log says how many each job learned.

Jobs of the kind `heap` run `heap_search.py`. Each component first has a short one beside the first searches, `--first` for at most a minute, one component after the other, as far as a tenth of the first hour of all processes goes; what doesn't fit into that waits for its turn among the others. Where both have no room side by side, the two take turns. All others begin one at a time for each component and only after its first search and, if that found anything to begin loops with, its first loops. Once nothing else is left to do they go on without the limit of their share. They have a share of their own, at most `--heap-share` of the time of all processes, a twentieth without it, and count
in no other share: the other jobs are the same and come in the same order, only later. Such a job takes as long as all before it for this component together, from one to ten minutes, and goes on where the last one ended; when a sweep is through it rests until there are new states. What it finds is kept in files of its own, `heap/NAME.jsonl` beside the memories, and takes no place, bar or room from others.
Components with the same calls share the pairs out, and each goes on with those of the others when all are through with their own.

Jobs of the kind `groups` run `loops.py --groups`, which ends by itself when all pairs are tried and what follows them has had its share (at most thirty minutes, and not beyond the end of the campaign), for each component with a call that ends a program: behind a setup that stands once in front, itself any call with any of its options, they try expensive calls with every call before and after them, all setups in equal turns, and give the best groups to the usual search for loops. A second run in the same job (`--setups 2`) does this with setups of two calls, only for calls that got no place behind a single one; its log says how many such setups run by themselves and how they were drawn if they are too many to try all. A third run (`--balance`) looks for groups in which one call makes the inputs of several others at once: it measures how much each call moves each level with a greatest value behind an expensive call's setup, computes how often two parts have to be repeated so that the level comes back to where it was, and tries only such groups, the most work for each unit sent first. Where no level goes both up and down it ends at once. There is one job at the beginning, and another when new numbers were learned.

The memory (`--memory`) has a file for each component, a line for each find, `woken` call, and state with its program. Only the best for each place
stays, and beside it up to four finds for the same call or part whose work is done at other places in the code; for loops the best of each call, list and trigger; `open` are loops that were not confirmed in time, the next job of the kind `loops`
begins with them. Of the states in which the same levels are high two stay: the cheapest, and the one in which the most light calls cost
clearly more or less than there. States and finds with a call in front that only the operator can make are marked `operator`: they have places of their own, never stand in the way of ordinary ones, and count as a gain only if they are also above what is known of the ordinary ones, and
pairs are tried behind such a state as seldom as behind one with a setting. `find.py` tells the expensive `step` of each find and marks it by the steps up to and with this one, so also what runs inside such a call. In an older memory, which
has no `step`, only states and the finds of `pairs` get the mark when they are read. Each state is asked for these costs (`light`) when it is checked. Finds by time have places of their own, and one counts as better or as a gain only if it is more than a quarter above
what the memory knows for the same part or the same calling step, by time or by the estimate of an ordinary find.
It belongs to a worker: after a new build the finds run again before they count. `--fill` puts earlier results and
saved programs into it; without that the run begins from nothing. What is
worth saving does not go to the saved programs by itself: give the results of the jobs, `LOG.jobs/*.search.json`, to `replay.py --take`.
