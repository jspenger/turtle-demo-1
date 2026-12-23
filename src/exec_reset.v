Require Import turtle.tla.TLA.
Require Import turtle.compat.sail.riscv.exec.

#[local] Open Scope tla_scope.

Definition _exec_until_reset (F : property state) : property (state * bool) :=
        fun beh =>
        exists beh' : behavior state,
                F beh'
                /\
                forall i,
                        (
                        (forall j,
                                0 < j <= i
                                ->
                                snd (beh j) = false)
                        ->
                        beh' i = fst (beh i)
                        ).

(* Execute `F` until the reset `bool` is true then reset (i.e., execute `F`
        until...)
        *)
Definition exec_reset (F : property state) : property (state * bool) :=
        (* Initial state: reset `bool` is false *)
        \lift1 (fun s : state * bool => snd s = false)
        \land
        (* Execute `F` until 'first reset' *)
        (_exec_until_reset F)
        \land
        (* Always 'after reset' execute `F` until 'first reset' *)
        [] (
                \lift1 (fun s : state * bool => snd s = true)
                \impl
                (_exec_until_reset F))
        .
