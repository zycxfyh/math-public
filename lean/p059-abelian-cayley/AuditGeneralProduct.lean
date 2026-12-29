import CubeTerminal
namespace AbelianCayleyBound
example : Fintype.card (Cube 3)=8 := cube_card 3
example : (2+3*2)*(4+2+1)<3*(5*2^2) :=
  cube_bound 5 4 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
example : ¬((2+3*2)*(2+2+1)<3*(3*2^2)) := by decide
example : ¬ IsOrientation (⊤:SimpleGraph Bool) (fun _ _=>False) := by
  intro h
  have H: (⊤:SimpleGraph Bool).Adj false true := by decide
  exact ((h false true).1.mp H).elim id id
example (x y:Cube 4) : ∃p:(cubeGraph 4).Walk x y,p.length≤4 := cube_short_walk 4 x y
#print axioms finite_order_orientation
#print axioms product_orientation
#print axioms product_degree
#print axioms product_horizontal
#print axioms product_vertical_step
#print axioms product_vertical_walk
#print axioms product_paths
#print axioms cartesian_general
#print axioms cube_growth
#print axioms cube_bound
#print axioms cube_card
#print axioms cube_short_walk
#print axioms cube_degree
#print axioms horizontal_odd_data
#print axioms cartesian_odd_cube
#check cartesian_general
#check cartesian_odd_cube
end AbelianCayleyBound