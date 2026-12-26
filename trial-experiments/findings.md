# Findings so far
(authored by agents)

- Dec 25, static-web-server, 12 rounds, all 720 cells, none disturbed at its last try (19 runs repeated); stopped once by a restart of the host, round 8 run again whole:
    - on Lion, no choice differs from Lion as planned by more than the twins do from each other, except single small cells
    - on changed Tokio, the last worker's queue has the shorter P99 at 20 to 60% load (e.g. 40%: -73% against Lion, waker's queue -26%); the slot changes nothing
    - Lion needs less CPU time per request (Tokio +4 to +9%) and handles more at full speed (Tokio -6 to -9%)
    - Lion's P99 is much longer than Tokio's from 40% load on, e.g. 43 ms at 60%, against about 10 ms (changed Tokio)
- Cause of that long tail: while a Lion worker compresses a large file, nobody watches its sockets (raw/cause_1225, all6 and small6: 6 rounds of 5 s on spare CPUs, at 60% load; no run still disturbed)
    - with files up to 40 KB only, at a similar CPU use, the medians of P99 are 1.38 ms for Lion, 0.99 changed Tokio, 1.23 released. With all files 43.7, 9.1, 28.3
    - not the missing pause: changed Tokio without its pause after 128 operations has P99 9.7 ms, with it 9.1 (+14%, 95% interval -19 to +62)
    - made-up program `sockets`, 64 connections, one of 8 workers always busy, 5 runs of 2 s: connections stuck over 3 ms for 11% of the time on Lion (1 to 22), about the 1/8 that one worker's sockets would give. Changed Tokio 0.3% (0 to 1.5), released Tokio 40% (37 to 42)
    - in released Tokio, the busy worker is probably often the one that watches all sockets; not shown. The first count, by number of answers, misled: stuck clients ask less often
- Dec 25, axum with PostgreSQL, 12 rounds, all 720 cells, none disturbed at its last try (14 runs repeated):
    - on Lion, the choices leave P99 as it is, within the noise. The waker's queue needs less CPU time per request: -17, -13, -6, -2% at 20, 40, 60, 80% load; with the slot too: -23, -19, -10, -3%. The slot alone: -6, -4, -2, 0%. At full speed only both together differ: +1% requests
    - the waker's queue also shortens P50 on Lion by 2 to 7% up to 80% load
    - Lion's P99 is less than half of all Tokio versions' at 40 to 80% load (Tokio +108 to +162%), but Tokio needs 8 to 23% less CPU time per request (at 40 to 90% load). Cause of either not known yet
    - at 90% load the P99 of the twins differs by up to 45%: no claims there about Lion's choices
