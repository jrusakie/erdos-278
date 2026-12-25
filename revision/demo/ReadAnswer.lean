import Frontier.Maximum

/-!
Run from a verified project's proof directory with
lake env lean --run /path/to/ReadAnswer.lean 2 6 10

This display program calls the integer parts of the public answer and
its witness. The theorem on those definitions is in Frontier.Maximum.
Input parsing and printing are outside the proof. Supplying no arguments
means the empty set. Output row order is increasing modulus.
-/
open Frontier Erdos278

def display278 (A : Finset ℕ) (large : Bool) : IO UInt32 := do
  let n := fun i : ↥A => i.val
  let rows := (Finset.univ : Finset ↥A).sort (· ≤ ·)
  let L := period n
  let sizes := rows.map fun i => i.val.gcd (spanOf n (Finset.univ.erase i))
  if !large && (A.card > 16 || sizes.prod > 4096) then
    IO.eprintln "Large table possible. For small examples use 2 6 10. Override with --large."
    return 2
  let H := holes n (canonical A)
  let labels := residues A
  IO.println s!"moduli    {rows.map n}"
  IO.println s!"residues  {rows.map labels}"
  IO.println s!"period    {L}"
  IO.println s!"holes     {H}"
  IO.println s!"maximum   {L - H}/{L}"
  return 0

def main (args : List String) : IO UInt32 := do
  let large := args.head? == some "--large"
  let inputs := if large then args.drop 1 else args
  match inputs.mapM String.toNat? with
  | none =>
    IO.eprintln "Use positive integer moduli."
    return 2
  | some xs =>
    let A := xs.toFinset
    if 0 ∈ A || A.card != xs.length then
      IO.eprintln "Use distinct positive moduli."
      return 2
    display278 A large

