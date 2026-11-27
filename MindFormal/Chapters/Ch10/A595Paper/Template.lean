import MindFormal.Chapters.Ch10.A595Paper.Simulation
import MindFormal.Tools.A595Paper.ProgramComplete

set_option linter.style.header false

/-! # F3: persistent paper and native physical control

This is the shared entry module. Its physical contract is `native_local_event`.
It takes a finite glyph alphabet, literal initial integer tape, one fixed
initialization command, one fixed three-square command table, a common prepared
value vector, a finite operation count and horizon, and the ordinary complete
finite-Brownian ground. The horizon must contain the operation count plus one.
It constructs the admitted fixed CR0 mind, the strict-past local paper world,
and a measurable event of mass at least `1 - count / (51200 * primitiveCap)`.
On that event, each command is an actual native V act at the next carried
release, each returned view is the literal history fold, and exactly its
recognition content is aware at alpha .2. The run carries the entire state
and both native IV/V records; it never resets between commands.

The proof uses the ordinary zero-floor activity reflection, the actual full
relation matrix minus its original innovation, vector comparison and re-entry,
and conditional innovation bounds at actual native stopping cuts. Links and
all values remain unbounded, and all gain, value, attention and action terms
of the installed CR0 mind remain present. Constant coefficient corners are
used only at the signatures explicitly supplied by that construction.

The reusable discrete contract is `CodeLayout.complete_program`, followed by
`compile_run` and `compile_halt`. It takes only finite data-encoding facts and
the pure topological operand-availability fact; it proves every unary operand
search, read, NOR write, instruction advance and canonical report, with an
explicit cubic count. `localTable norTable` has a fixed finite control and
alphabet independent of register addresses and program length. Compilation
implements a machine transition with five or six permitted local commands.

A consumer supplies its finite program as initial paper data, proves the
`CodeLayout` encoding and pure program meaning, and instantiates these two
contracts. It then proves its fixed native decoder and finite battery result.
No successful command stream, interpreter, desired event, row enclosure,
conditional chance, or neural reset is an input. The first consumer is the
installed 197-gate program in `A595Paper/Profiles`; all 512 input rows use the
same mind, table, preparation, positive noise amplitude and alpha .2 decoder.
-/
