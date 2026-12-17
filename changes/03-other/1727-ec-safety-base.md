- The semantics has a mode `total_init`, in which an instruction defines all
  its outputs, an array-filling operator `Oarr_fill`, and assumptions:
  assertions that a pass has established, whose failure can be kept apart as
  an event
  ([PR #1727](https://github.com/jasmin-lang/jasmin/pull/1727)).
