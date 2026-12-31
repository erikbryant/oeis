/- Tools for large tables of integers.  Nothing here needs to be trusted, except that `readTable`
reads a text file correctly; see `RecurrenceCoefficients.lean` and `ARecurrenceCoefficients.lean`. -/
import Lean
namespace DieWalks
open Lean Meta Elab Term

unsafe def evalTableImpl (e : Expr) : TermElabM (List (List Int)) :=
  evalExpr (List (List Int)) (mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkConst ``Int))) e
@[implemented_by evalTableImpl] opaque evalTable (e : Expr) : TermElabM (List (List Int))

/-- `computed% t` runs `t` while the file is being compiled and puts the resulting table in its place. -/
elab "computed% " t:term : term => do
  let ty ← mkAppM ``List #[← mkAppM ``List #[mkConst ``Int]]
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalTable (← instantiateMVars e))

/-- Read a table of integers: one row per line, separated by spaces. -/
def readTable (s : String) : List (List Int) :=
  ((s.splitOn "\n").filter (· ≠ "")).map fun l => ((l.splitOn " ").filter (· ≠ "")).map String.toInt!

end DieWalks
