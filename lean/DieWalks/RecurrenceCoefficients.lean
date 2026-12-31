import DieWalks.Computed
namespace DieWalks

/-- The polynomials `p_0, ..., p_7`, read from `recurrence_T7.txt` while this file is compiled.  Each is a
list of coefficients, constant term first. -/
def recurrenceT : List (List Int) := computed% readTable (include_str "../../recurrence_T7.txt")

end DieWalks
