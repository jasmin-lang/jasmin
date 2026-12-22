# Removal of assertions

This pass erases the [assertions](../../language/syntax/code.md#assertions)
(`assert(...)` instructions) from the body of every function and the `requires`
and `ensures` conditions of the
[safety annotations](../../language/syntax/structure.md#safety-annotations)
of functions.
Since the program is assumed safe, removing assertions has no effect on its
behavior.
