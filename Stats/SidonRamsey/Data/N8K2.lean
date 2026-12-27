import Stats.SidonRamsey.Check

namespace Stats.SidonRamsey.N8K2
open Stats.SidonRamsey

def n : Nat := 8
def k : Nat := 2
def refl : Bool := true

def data : List (List Nat × Rec × List Rec) := [
  ([], Rec.br [],
   [Rec.p0,
    Rec.p0])]

end Stats.SidonRamsey.N8K2
