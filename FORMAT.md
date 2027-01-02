# The format between the search and a worker

This is the boundary of padloper. Whatever program speaks this format can be a worker, in any language. The C++ worker and `build.sh` that come with padloper are the usual way to get one: an adapter then says only what there is to call ([ADAPTERS.md](ADAPTERS.md)).

## What a worker has to be able to do
Beside speaking the format a worker has to
- start its attempts (`tries`) from a copy of its running process, or something that comes to the same: many small programs begin in a state that took long to reach, and none may see what another did;
- count only what is measured: the calls of the component, not what it does itself to prepare them or to read the program;
- give the same counts for the same program, every time and on a busy machine.

## What the search expects
A folder for each component with
- **`schema.json`**: what there is to call.
- **`worker`**: runs programs and says what each call cost. Every cost in a result comes from it. With `--schema` it prints the schema.
- **`worker_cov`**: the same calls with counters on the code paths. It shows the search which programs reach something new; no cost in a result comes from it. Its argument is the number of an open file, see Code paths.
- **`worker_full`**: the same with more to measure: time, memory, allocations, and where in the code the work is done. It is a program of its own because one instruction more in the allocator would change every cost. It is only asked about finished finds.
- **`worker_cmp`**: only for `find.py --compared`, and only built then: like `worker_cov`, and it also says which values the code compared, see Compared values. It is a program of its own because that slows it down.
- **`key`**: any text that changes with the build. It tells whether earlier results still belong to this worker, for `replay.py` and for the memory of long runs.

`build.sh` puts these files there. A project that names a script of its own as `build` in `padloper.json` has it called with the same arguments, `[--ask|--compared] COMPONENT SRC OUTDIR`, and it has to leave the same in OUTDIR. SRC may be empty. With `--ask` it builds nothing and ends with 0 if OUTDIR is up to date. With `--compared` it builds only `worker_cmp`, for the worker that is in OUTDIR; a script that can't has to end with another number, then `find.py --compared` ends with what it said. If it cannot build it ends with another number and says why on its error output. `replay.py` and `find.py` call it every time, so it should do nothing if nothing changed, and then leave `key` as it is.

A worker reads one program for each line of its input and answers each with one line, in the same order. Every program starts with an empty component, so programs cannot influence each other. The same program has to cost the same every time; what is drawn at random has to be fixed. The searches refuse a worker that cannot answer the program `{"steps":[],"seed":1}`.

If the input of `worker` is a listening socket, it is a **keeper**: it holds full states for all processes of a search. Each request is a connection. The client sends the name of a state, 16 bytes. The keeper answers with a line: `1` if it does not know the state, otherwise `0`, then a space and the name for each state that it holds. After a `1` the client sends the program that reaches the state, as a line, and then in both cases the program with the `tries`, whose `steps` are empty, as another, and closes its side. The keeper writes the answer and closes. A connection without a name only gets the line. The keeper decides itself which states it gives up.

`PADLOPER_ROOM` in the environment says how many MiB of memory a worker or keeper may use. The searches set it, from the memory of their unit or, if `PADLOPER_JOB_ROOM` says fewer MiB, from that. All settings that begin with `PADLOPER_` reach it. `PADLOPER_LEARNED` gives the searches learned numbers, `[["Call","argument",number],...]`; `find.py --compared` lists those that it learned as `learned` in its result.

## schema.json
```
{"component":"NAME","version":1,
 "calls":[{"name":"Add","trigger":["client"],"args":[ARG,...]},...],
 "limits":{"NAME":value,...},                          numbers that hold in the component
 "meters":[{"name":"...","max":value or null},...],    its fill levels
 "sent":{"name":"bytes","speed":10000000},             what costs are divided by, and how much of it can come in a second
 "prices":[{"name":"..."},...],                        what is listed beside it; optional in each: "assumed":true, "payer":"WORD", "ins":N with "what":"TEXT"
 "triggers":{"client":0,...},                          who outside can bring calls about: the least seconds from one time to the next
 "waits":[60,86400],                                   the spans to which waiting in saved programs is cut
 "on":["..."],                                         optional: settings of the whole run that the programs do not show
 "excluded":["...",...],"choices":["...",...]}         for the reader: what is left out, what was decided by hand
ARG = {"name":"item","kind":"id","of":"item","lo":0,"hi":999}            the number of an object; the same "of" is the same kind of object
    | {"name":"size","kind":"int","lo":..,"hi":..}
    | {"name":"mode","kind":"choice","options":["a","b"]}                the value is the number of the option
    | {"name":"items","kind":"list","of":"item","lo":..,"hi":..,"max_len":..}
      "of" of a list may also be "int" (lo..hi) or "choice" (then with "options")
      a list of "int" may also have "made_by":["NAME",...]: programs of these other components make its values
```
`lo` and `hi` are included. The order of the calls means nothing. A call may also have
- `"auto":true`: no program can write it. The component always makes it with another call. It has its own entry in `calls`, and its cost is part of the step's.
- `"finish":true`: it carries out what the calls before it only write down. Every try ends with it.

What triggers and prices mean is in [ADAPTERS.md](ADAPTERS.md).

## Program
```
{"id":7,"steps":[STEP,...],
 "loop":{"from":2,"to":4,"rounds":5},    optional: the steps 2, 3 and 4 of the outermost level (from 0) run 5 rounds in all, later steps once after them
                                          "pass":S (optional): each round ends with what the component does by itself after S seconds
                                          "looks":[round,...] (optional, rising): digests after these rounds only
 "digest":"steps"|"end"|"none",           "end" if it is left out; each round of a loop has one unless it is "none"
 "trace":true,                            optional: the instructions of every call, step by step
 "make":true,                             optional: the answer also has "made"
 "cov":"new"|"last"|"each"|EDGE|"none",   worker_cov only, "none" if it is left out
 "compared":true,                         worker_cmp only, optional: the last step also has "compared", what the code compared in it
 "only":["steps","ins",...],              optional: the answer has only the fields with these names, at every level, also in its tries
 "odd":N,                                 optional: stop when more than N calls were odd ones
 "seed":N,                                optional: a new component whose random numbers start from N; 0: the usual ones, only the addresses differ
 "max_ins":N,                             optional: stop after N instructions. The call that runs goes on to its end; what the worker does beside the
                                          measured calls ends after at most N more
 "max_heap":N,                            optional: stop when the heap of the process is N bytes larger than when this program, or this try, began, without what
                                          the worker writes down for the rounds of a loop
 "tries":[PROGRAM,...]}                   optional: each runs in a copy of its own of the state that the steps reached. Only "max_ins" may follow
STEP = {"c":"Add","a":{"item":VAL,...},"n":100}               a call, repeated "n" times (1 if it is left out)
     | {"n":50,"s":[STEP,...]}                                steps that are repeated together, at most 16 levels deep
       "pass":true (optional, in both)                        every repeat counts as a round: what "pass" of the loop says also comes after each
VAL  = integer
     | {"b":base,"k":[k0,k1,...],"r":kr,"m":mod,"s":seed}     each field optional
     | for a list: the same with "n":length and "e":step from one element to the next; or [v0,v1,...]
```
A value is `b + x` with `x = k0*i0 + k1*i1 + ... + kr*round + e*element`. `i0` counts the outermost repeat around the call, then inwards; the `n` of the call itself is the last. Every STEP adds one, also with `n` 1. `round` is the round of the loop, 0 before it. With `m` > 0 `x` is taken modulo `m`, never negative, and with `s` > 0 also put through a fixed permutation of 0..m-1. Left out arguments have their `lo`, a choice its first option, a list no elements. So `{"n":20,"s":[{"c":"Add","a":{"item":{"k":[100,1]}},"n":100}]}` adds the items 0 to 1,999.

The value of a list that others make is `{"made_by":"NAME","program":{...},"at":i}`: entry `i` of what this program of the component NAME answers in `made`. A worker never sees that. The search asks the worker of NAME, in the folder beside, and puts the numbers there; so a saved program with such a value needs both workers; `replay.py` builds both.

Numbers of objects may be above `hi`, so that loops can always use new ones. Any other value outside its range, and a call that is not valid in the state it meets, makes the call **skipped**: it does not run, costs nothing and is counted. That is no error.

A call that ran, but whose component would not take what it was handed, as a whole, is **refused**: `"refused":N` says how many of them a step, an entry of `calls` or each round of a loop had. They count in `calls` and in every cost. The field is left out where there is none.

## Answer
```
{"id":7,"ok":true,
 "steps":[{"calls":..,"skipped":..,"refused":..,"ins":..,"kins":..,"l2":..,"allocs":..,"peak":..,"sent":..,"paid":{"NAME":..},"ret":..,"odd":..,"part":"NAME",
           "room":{"LIMIT":[used,floor,of,most]},"meters":{"NAME":..},"digest":"16 hex digits","shape":"16 hex digits","trace":[..],"cov":[[edge,count],..]},...],
 "calls":{"Add":{"calls":..,"skipped":..,"refused":..,"ins":..,"max":..,"max_step":..,"max_at":..,"max_kins":..,"max_l2":..,"max_allocs":..,"max_peak":..,"max_ret":..,
                 "top_peak":..,"top_step":..,"top_at":..,"top_ins":..},...},
 "whole":{"Add":{"PART":{"max":..,"max_step":..,"max_at":..,"with":{"NAME":..}},...},...},
 "loop":{"ins":[one for each round],"kins":[..],"l2":[..],"allocs":[..],"skipped":[..],"refused":[..],"sent":[..],"waited":[..],"paid":{"NAME":[..]},"pass":[..],
         "calls":{"Add":..},"meters":[[..],..],"looks":[..],"held":[..],"digest":[..],"shape":[..],"stable":true,"cost":..},
 "meters":{..},"digest":"..","shape":"..","odd":..,"stopped":true,"full":true,"cut":[step,at],"heap":..,"setup":..,"tries":[ANSWER,...],
 "spent":..}
```
What it costs:
- `ins`, `kins`: instructions of the measured calls, and those of the kernel for them. `l2`: cache misses, which are never the same twice. `allocs`: allocations. `peak`: the most heap above that at the begin of the step, or of the call.
- `calls[NAME].max`: the most expensive single call. `max_step` and `max_at` say which: the step, and the number of the call in it, from 0 and with the skipped ones. The other `max_` fields belong to the same call.
- `calls[NAME].top_peak`, optional: the largest `peak` of all executions of NAME, whatever they cost, each with its parts in it; `top_step` and `top_at` say which one it was, `top_ins` what it cost together with its parts. It is often not the most expensive one, to which the `max_` fields belong; and where a call has parts, `max` is without them but `max_peak` with them. What was cut off in the middle does not count here.
- `calls[NAME].own_peak`, optional, from worker_full and only if `only` names it or `top_own`: the most that the component itself had made in one execution of NAME and not yet given back, compared to the begin of the execution, parts included, and the largest of all executions; `own_step`, `own_at` and `own_ins` say which one it was and what it cost, like the `top_` fields. What the adapter marks with `padloper::OwnWork` isn't in it, nor what was made outside the measured calls. `top_own` is the same number for the execution that `top_peak` is about. It is the highest sum of the component's own, which may come at another moment than the peak of the whole, so it isn't the component's share of that peak. An execution that first frees what others made and then makes as much itself has an `own_peak` above its `top_peak`. Behind a state it is given only if the state was built with it, as `loop.made` below. It takes work in every allocation: with it the instructions, times and cache misses of the same run are higher.
- `whole[NAME][PART]`: only for calls that make others inside. For each PART that cost the most in some execution, the most expensive of these executions with everything in it, and in `with` what each call in it cost. `part` of a step is the PART of its most expensive execution.
- `sent`, `paid`, `waited` (microseconds): what it takes to bring the calls about, in the words of the schema. A step has only those of `paid` that are not 0.
- `room`: how far the calls went toward a limit. `used` is a level between `floor` and `of`, added up over the calls of the step, `most` the largest of one call. It is what was asked for, so it can be above `of` when a call was refused. A number can go up about `(of - floor) / (most - floor)` times before the limit stops it. A limit that is not there was not stated.
- `loop.pass`: instructions of what the component does by itself, for each round.
- `spent`: all instructions of the run, with reading the program, the way to the state and the digests. Budgets count this.

What state it left:
- `meters`: the fill levels. `digest`: everything that can be seen of the state. `shape`: the same without the numbers of objects and without absolute time. Neither may change the component.
- `loop.held`, optional: the whole heap of the process at the end of each round, with `looks` only of those rounds, read outside of everything that is measured and without what the worker itself writes down for a round. It has the component's memory and also what the adapter keeps for itself, so by this number alone no loop grows: an adapter that remembers every object it made grows too.
- `loop.stable`: `shape` was the same after each of at least 3 rounds. `loop.cost`: the least `ins` of a round after the first, 0 if the loop is not stable.
- `ret`: what the last call returned, as a number.
- `made`, only with `"make":true`: `[{"value":[..],"ins":..,"sent":..},...]`, what the program made that arguments of other components take, each once, with what it cost here and how much of `sent` it takes there.
- `odd`: how many calls would not have been made in the state they met, whatever comes from outside. They run all the same. From the first one on, `calls` and `whole` also have `fair`, `fair_step` and `fair_at`, the most expensive before it.

How it ended:
- `stopped`: at `max_ins`, at `odd`, or, with `full`, because hardly any memory was left. With `heap_limit` it stopped at `max_heap`; that is looked at between two calls, so one call can go beyond it. `cut` is the call that was ended in the middle; its cost is at least what the answer says.
- `setup`: with `tries`, what it cost to reach their state. A program whose text up to `"tries"` is that of a state that is still there may start from it; `spent` then has only the tries.
- `heap`: the most heap of the process.
- `{"id":7,"ok":false,"err":"...","spent":..}`: the program could not be run. A crash of the component is `"err":"signal N"`.

## Code paths
`worker_cov` numbers the edges of the code. With `"cov":"last"` the last step has the count of every edge it ran, with a number only that of this edge, with `"each"` every step has all its counts. With `"new"` each step that is a single call has only the edges that are worth an answer: the count is at least what the search asks for, and no shorter program had it before.

For that the worker maps the file whose number is its argument, shared with all other processes of the search: 2^20 cells for each call, in the order of the schema, one for each edge, each of four 32-bit numbers. The first is the count that is worth an answer, the second the length of the shortest program that had it, the third how many programs came by, up to 1,000, the fourth whether the search took it on. The search writes the first and the last, the worker the others.

**Compared values.** With `"compared":true` the last step has `"compared":[[place,a,b],...]`: the two values of each comparison of whole numbers that the component's code made in it, each once, in the order in which they were seen last, at most the last 4,096 comparisons. `place` is where in the code, any number that stays the same in a build; a switch counts as a comparison with each of its first 32 cases. A call that was skipped has them too, its last ones say what ended it. The search changes a number of the program by 1 and looks which side follows: the other side says which number would fit. The compiler may turn two bounds into one comparison, `lo <= n && n <= hi` into `n - lo < hi - lo + 1`, so neither side has to be the number itself. `cov` is never asked of worker_cmp.

**Groups.** The line `{"group":N}` says that the next N lines are small programs that only ask for counts. `worker_cov` may run them one after the other in one process if it puts back all memory in between, and answers each with its own line. If one crashes, its answer says so and the rest go on. `worker` ignores the line, so a cost always comes from a process of its own.

## worker_full
In `calls` and `whole` it also has, with `max_` in front,
- `ns`: the time that the thread ran.
- `got`, `freed`: bytes allocated and given back.
- `alloc_ins`: the instructions inside the allocator, only if the program has `"inside":true`; the time is worth nothing then.

`rounds` has all of this for each round of a loop, and `parts` in `whole` says for each call inside its `ins`, `ns`, `l2`, `allocs` and `times`, how often it ran.

`loop.made` is `{"component":[..],"returned":[..],"outside":[..]}` for the same rounds as `held`, whose sum it is: the heap that is there, by who made it. `component` was made inside a measured call, `returned` too, but by the adapter in a callback, and only what it marks with `padloper::OwnWork`; `outside` was made by the adapter between the measured calls. A result that a call hands back counts as `component` until it is freed, so an adapter that keeps results has to keep copies. So what the component piles up shows in `component`, and what the adapter remembers does not. An object that the adapter makes, hands over and keeps a hold on as well, as is usual with shared pointers, counts as `outside`, also if the component will not let go of it: if only `outside` grows, this says nothing about who would have to give it back. A try behind a state has it only if the state was built with it, that is if `only` of the program that made the state names `made`, `own_peak` or `top_own`; then what the component had made in the state counts as `component` too. Behind any other state it is left out, because nobody knows whose the pieces are that are there. It takes work in every allocation, also in the measured part: with it, the instructions, times and cache misses of the same run are higher, so the cost of a loop comes from another run.

With `"places":[[STEP,EXECUTION,EVERY,NAME],...]` it says for each entry where in the code the work was done: how often each place was met when the kernel looked every EVERY instructions during this execution, of the part NAME or, if it is empty, of all of it. A place is an address in `worker_full`, whose name the search looks up with `nm`, or the name of a function in a library.
