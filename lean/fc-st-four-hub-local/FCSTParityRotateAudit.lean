import FCSTParityRotate
open FCSTParity

namespace FCSTParityAudit

def labeledTail : List (Nat × Nat) := [(10, 2), (20, 3)]

theorem reversed_exact :
    revFrom 1 labeledTail = [(20, 2), (10, 1)] := rfl

theorem pivot_exact :
    rotateSuffix 30 1 labeledTail = [(30, 3), (20, 2), (10, 1)] := rfl

theorem inverse_exact :
    rotateSuffix 9 3 [(20, 2), (10, 1)] = [(9, 1), (10, 2), (20, 3)] := rfl

#print axioms FCSTParity.revFrom_vertices
#print axioms FCSTParity.revFrom_labels
#print axioms FCSTParity.revFrom_involution
#print axioms FCSTParity.rotate_legs
#print axioms FCSTParity.rotate_back
#print axioms reversed_exact
#print axioms pivot_exact
#print axioms inverse_exact

end FCSTParityAudit
