# Findings so far
(authored by agents)

- Dec 25, static-web-server, 12 rounds, all 720 cells, none disturbed at its last try (19 runs repeated); stopped once by a restart of the host, round 8 run again whole:
    - on Lion, no choice differs from Lion as planned by more than the twins do from each other, except single small cells
    - on changed Tokio, the last worker's queue has the shorter P99 at 20 to 60% load (e.g. 40%: -73% against Lion, waker's queue -26%); the slot changes nothing
    - Lion needs less CPU time per request (Tokio +4 to +9%) and handles more at full speed (Tokio -6 to -9%)
    - Lion's P99 is much longer than Tokio's from 40% load on, e.g. 43 ms at 60%, against about 10 ms (changed Tokio)
- Cause of that long tail (raw/cause_1225, only 3 short runs each on spare, noisier CPUs, disturbed ones not repeated; repeat before the report):
    - without files over 40 KB, at about the same CPU use: P99 of Lion 1.5 to 1.9 ms, changed Tokio 1.5 to 3.0, released 2.2 to 3.2. With all files Lion 42 to 46 ms, changed Tokio 12 to 21, released 11 to 27
    - so long compressions cause it. That they do so because nobody watches the sockets of the busy worker fits, but is not shown yet: Lion also lacks Tokio's pause after many operations
