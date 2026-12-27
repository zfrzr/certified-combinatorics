import Stats.SidonRamsey.Check

namespace Stats.SidonRamsey.N15K3
open Stats.SidonRamsey

def n : Nat := 15
def k : Nat := 3
def refl : Bool := true

def data : List (List Nat × Rec × List Rec) := [
  ([], Rec.br [],
   [Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false,
    Rec.clique false])]

end Stats.SidonRamsey.N15K3
