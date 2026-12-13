for m4, we care about the semantics.sml, typecheck.sml, and model.sml files, that is where most of the work will be done. read through the comments as some i added and others were already there as a part of the default domain template that was provided.

# Group 2 - Milestone 4 Interpreter

How to run: load the group2M4 domain in B4, pick a program in Target/0 and run the transformation
(Transformation/TL_Modules/interpret.tlp). The interpreter type checks the program, runs it, and then
prints the final program state (environment, counter, store).

## Test programs (Target/0) and expected output

| Program | What it shows | Expected output |
|---|---|---|
| three_x_plus_1.tgt | our version of the professor's 3x+1 program | 240, 423, 888, 2 |
| test_scope.tgt | blocks, shadowing, re-declaration | 1, true, 1, 5, 7 |
| test_incdec.tgt | pre/post ++ and --, as expressions and statements | 5, 6, 7, 7, 5, 7, 5, 11 |
| test_operators.tgt | precedence, associativity, ^, abs, div, mod, not, comparisons | 14, 20, 3, 512, -4, 1, 7, 4, 3, 2, -4, 3, false, true, true, true, true, true |
| test_shortcircuit.tgt | and/or stop early (no divide by zero, no x++) | 0, 2, 0, 0, 1, true |
| test_control.tgt | for, while, if / else if / else, empty block, block in a loop | 55, 3, 2, 1, 3, 4, 0, 1, 4 |
| test_typeerror.tgt | type checker catches a bool := int | type check FAILED (model_error) |
| test_runtimeerror.tgt | variable used before it has a value | 1, then accessStore error (runtime_error) |
| test_dividebyzero.tgt | division by zero | 1, then division by zero error (runtime_error) |
| testTypeOf.tgt | Alejandro's typeOf test lines (uses undeclared x and y and has type errors on purpose) | stops in the type checker |

The final program state of three_x_plus_1 only has sum and sum2 in the store, which shows the locations
used inside blocks are given back when a block ends (no memory leak).
