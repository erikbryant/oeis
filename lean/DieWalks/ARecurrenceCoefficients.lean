import DieWalks.Computed
set_option maxRecDepth 20000
namespace DieWalks

/-- The polynomials `q_0, ..., q_14`, read from `recurrence_a.txt` while this file is compiled.  Each is a
list of coefficients, constant term first. -/
def recurrenceA : List (List Int) := computed% readTable (include_str "../../recurrence_a.txt")

end DieWalks
