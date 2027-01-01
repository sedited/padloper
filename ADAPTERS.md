# Adapters

What a project has to bring so that padloper can search its components. `example/` is a small one that is complete.

## A project
All tools run in the folder of the project. It has a file `padloper.json`, whose paths count from there:
```
{"adapters": "adapters",     a folder for each component, and `common` for headers that several share
 "corpus": "corpus",         the saved programs, one file for each component; `replay.py --take` makes it
 "out": "out",               where the workers are built
 "settings": "settings.sh"}  how they are compiled and linked
```
Then, in that folder:

    python3 padloper/search/find.py COMPONENT                      search for expensive calls
    python3 padloper/search/loops.py COMPONENT RESULTS...          search for loops, from what find.py found
    python3 padloper/search/replay.py                              run the saved programs again and report changed costs
    python3 padloper/search/replay.py --take RESULTS...            save what is worth it, on a branch of its own
    python3 padloper/search/rounds.py NAME=FOLDER... --memory DIR --log FILE
                                                                   search for hours; each round starts from what is known

`--help` lists the options, [RESULTS.md](RESULTS.md) says how to read what they print.

An optional entry `build` names a script of the project's own that is called in place of `build.sh`, with the same arguments; what it has to leave is in [FORMAT.md](FORMAT.md). Then `settings` is not needed.

`settings.sh` is read by `build.sh` and sets `CXX` (clang++, for the counters of code paths), `FLAGS` and `LIBS`, both arrays. `SRC` is the source tree as it was given to `build.sh`; it may be empty, then the file sets the usual one.

`build.sh COMPONENT SRC OUTDIR` builds `worker`, `worker_cov` (counts code paths), `worker_full` (also time, cache misses and memory) and `schema.json`. It builds again only if something changed that the last build read. `build.sh --compared COMPONENT SRC OUTDIR` adds `worker_cmp` to a folder that is up to date (says what the code compares); `find.py --compared` calls it.

## What an adapter brings
A folder with the name of the component, with `adapter.cpp` and `sources`. Each line of `sources` is one of
- `FILE`: a source file of the component, below `SRC`
- `@FILE`: a file of the adapter that is compiled with access to private members, for example one that includes a source file and adds a view of its inside
- `=SYMBOL`: calls of this function from other files go to `__wrap_SYMBOL` in the adapter, which may call `__real_SYMBOL`. So a part of a call gets a name and a cost of its own (`part.h`)
- `+NAME`: the sources of the adapter NAME

`adapter.cpp` includes `worker_main.h`, derives from `padloper::Component` and ends with `PADLOPER_MAIN(ItsType)`:
```
static Schema schema();                                    what there is to call
bool exec(int call, const Values& a, Meter& m, i64& ret);  runs one call; false: it is not valid now
void meters(std::vector<i64>& out);                        the fill levels, in the order of the schema
void digest(u64& exact, u64& shape);                       the visible state, and the same without object numbers and absolute time
void pass(i64 seconds, Meter& m);                          optional: what the component does by itself after so much time
static void random();                                      optional: fixes what the component draws at random, by g_seed
```
- **exec()** measures with `m.run([&] { one call of the component; })` and nothing else: what the adapter does around it is not counted. `m.run_as(other, ...)` is for a call that the component always makes with this one; the schema marks it `automatic`, no program can write it.
- **Heap.** What is allocated inside `m.run()` counts as made by the component, what the adapter allocates around it as made outside. So inside a measured
  call an adapter keeps no more than it needs, for example in functions that the component calls back, and it makes lists, copies and logs of its own outside. What it keeps for itself
  over many calls (objects that it made, answers) should not grow with every round where that can be avoided: the searches can't tell it from something that the component holds on to.
  But the number of an object has to go on meaning the same object, so a store isn't cut for that.
- **A call that is not valid** in the state it meets returns false. It is skipped, costs nothing and is no error. An adapter never lets a call through that the component would not get in reality; if one is only unusual, it adds 1 to `odd`.
- **What the component refuses** is for the component to say: the adapter hands it on, sets `refused` if the component did not take it as a whole, and returns true. The call was made and its cost counts. This matters most for a call with `finish`: after a refusal the searches do not take the calls before it for ones that worked, and list loops of refused rounds apart.
- **What it costs to bring a call about** is said by exec(): `sent` is what the searches divide by, `waited` the time in microseconds, `paid[i]` the other prices of the schema, in their order. Without `sent` no loop can be listed, because loops are compared by instructions for each unit of it.
- **Limits.** `use(LIMIT, used, floor, of)` says how far a call went toward a limit of the schema, so the search knows how far a number can still go up.
- **What the adapter allocates inside a measured call**, in a callback that stands for something else, is taken for the component's. `padloper::OwnWork own;` at the begin of such a callback says that it is not; only worker_full listens to it, in the other workers it is nothing. What a call hands back was made by the component and counts as its own as long as it is there, so an adapter that keeps a result copies it outside the measured call and lets go of the original.
- **Another seed** makes a second component in the same process, so the constructor must not do what may happen only once.
- `digest()` must not change the component. If looking at it does, `in_copy()` looks in a copy of the process.

## The schema
- **Calls** have a name, triggers and arguments. An argument is an `id` (the number of an object; the same `of` is the same kind of object), an `int` or a `list`, with a lowest and a highest value, or a `choice` with its options. A list also has its greatest length. With every argument at its first option or lowest number a call that defines an object must be accepted: filling the component starts from there. The search also links objects into chains and stars, through a call that takes a new object and a list of others of its kind, or their plain number, or through a second call that names two objects. It takes them for linked if a fill level counts the links, or, with plain numbers, if `shape` is another one without the last link. What makes the object of an expensive call is tried with other arguments, and the object is offered to every other call that takes one of its kind, so the same `of` matters.
- **`taken`** names arguments, lists of numbers, whose values programs of other components make. If a component calls another one with something that takes a search of its own to write, both have an adapter, and the inner one hands on what it wrote: in exec(), if `making`, it calls `tell_made(value, ins, sent)` with the numbers that say it, what it cost and what it takes of `sent`. The outer adapter builds it from these numbers and returns false if they are none. The searches leave such an argument alone, until they are given results of the inner component (`find.py --from`, and `rounds.py` by itself). If a call has several such arguments, it gets values for all of them together. If the call cannot run in an empty component, its values go into the known programs that have it, and behind those that have not.
- **Equal names mean the same.** States and expensive programs of one component are also tried in the others (`find.py --from`, and `rounds.py` by itself). A call fits a call of the other component if one of their triggers is the same and they share arguments: the same name, the same kind and the same `of`; one object also fits a list of its kind, `thing` for example fits `things`. If all they share is the plain number of an object, the names of the calls have to be alike too. So give what is the same the same name and the same `of` in every adapter. With other names nothing is carried over, and the log says so.
- **`triggers`** names who outside can bring calls about, and how many seconds lie at least between one time and the next; 0 means as often as they like. The first that is 0 is the usual one. A call names one or more of them. Three words mean the same for every component: `clock` is time that goes by (every whole number of such a call is taken for seconds, and exec() says in `waited` how long it was), `build` a helper that only prepares an object and costs nothing (its first argument has to be the number of that object, an `id`), `setting` something that is chosen before the component begins. Every other word, for example `operator` or `query`, is for calls that nobody outside can bring about: the searches try them, but no loop repeats one. Like a `setting`, such a call may stand in front of a loop, once or a few times, if what a peer sends costs much only after it: the operator sets something up, and messages against it are expensive. These loops have lists of their own. So give a call the trigger that it really has: with the word of a peer it would get into the loops themselves.
- **`sent`** names what the searches divide by, in the plural with an s (`bytes`), and how much of it can come in a second (`speed`).
- **`prices`** names what is only listed beside that. `assumed`: it stands for an amount that is assumed, so loops that pay it come after the others. `payer`: loops that pay it are listed apart, under this word. `ins` and `what`: each of it costs the component so many instructions more that no call shows, and what for; loops then have a second number with them.
- **`waits`** are the spans of time to which waiting in saved programs is cut, the first of them with which a program costs as much.
- **A call with `finish`** carries out what the calls before it only wrote down. Every try then ends with it.
- **Meters** are the fill levels of the component. Those with a greatest value matter most: the search fills the component up to them before it tries the calls.
- **`limits`** are the numbers that hold in the component, **`excluded`** what the adapter leaves out and why, **`choices`** what was decided by hand.

A worker takes at most 128 calls, 4 prices, and 12 limits in one step.

## search/price.json
How many instructions of time one cache miss is worth (`miss`), and one instruction of the kernel (`kernel`), for the processor named in `cpu`. All searches estimate time with it. The price is a fit of measured times to instructions and misses of finds that mostly compute and finds that mostly wait for memory; for another machine it has to be measured again. A search on a processor with another name says so once, and goes on with the same price. Misses are what the kernel counts as `cache-misses`: on AMD Zen those of the L2 cache, on Intel those of the last level. If the processor offers no such counter, they are 0.
