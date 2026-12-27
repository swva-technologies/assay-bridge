module

public import Bridge.Refine.Compile

/-!
# External items of Rust's `core` that several crates use

Types and functions of Rust's `core` library that the code of more than one crate uses and Aeneas
does not translate, written by hand from their Rust source. They are part of the trusted base
(`docs/PLAN.md`, § 8). Those that one crate alone uses are in its `TypesExternal.lean` and
`FunsExternal.lean`. The names and types are those of the templates that `scripts/translate.sh`
writes under `translation/`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

/-- `core::array::iter::IntoIter<T, N>`: the elements still to be yielded, in order. -/
@[rust_type "core::array::iter::IntoIter"]
def core.array.iter.IntoIter (T : Type _) (_N : Std.Usize) : Type _ := List T

/-- `<[T; N] as IntoIterator>::into_iter`: all elements are still to be yielded. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type _}
    {N : Std.Usize} : Array T N → Result (core.array.iter.IntoIter T N) :=
  fun a => ok a.val

/-- `<array::IntoIter<T, N> as Iterator>::next`: the first element left, if there is one. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type _}
    {N : Std.Usize} :
    core.array.iter.IntoIter T N → Result (Option T × core.array.iter.IntoIter T N)
  | [] => ok (none, [])
  | x :: l => ok (some x, l)

/-- `core::hint::black_box`: the value itself. -/
@[rust_fun "core::hint::black_box"]
def core.hint.black_box {T : Type _} : T → Result T :=
  fun x => ok x
