/- Frozen direct proof trees, three disjoint native-check shards. -/
import FCSSWSixChecker
namespace FCSSWSix
def bucket6 : List (Nat × Cert) := [
  (128,(.fork 6 14 5 (.dead [6,14]) (.fork 1 14 11 (.dead [1,14,5]) (.dead [14,11]) (.fork 1 8 13 (.dead [11,1,8]) (.dead [8,13]) (.fork 7 3 13 (.fork 12 3 10 (.fork 7 9 11 (.dead [12,9]) (.dead [9,11,1]) (.dead [3,13,1])) (.dead [7,3,10]) (.dead [10,12])) (.dead [3,13,1]) (.dead [13,7])))) (.fork 12 9 5 (.dead [12,9]) (.dead [9,5,6]) (.fork 6 8 10 (.dead [5,6,8]) (.fork 12 3 10 (.dead [5,12,3]) (.fork 7 3 13 (.dead [7,3,10]) (.dead [8,13]) (.dead [13,7])) (.dead [10,12])) (.dead [10,12]))))),
  (129,(.fork 0 1 6 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 1 8 13 (.dead [11,1,8]) (.dead [8,13]) (.fork 7 3 13 (.fork 12 3 10 (.fork 7 9 11 (.dead [12,9]) (.dead [9,11,1]) (.dead [3,13,1])) (.dead [7,3,10]) (.dead [10,12])) (.dead [3,13,1]) (.dead [13,7])))) (.dead [1,6]) (.dead [6,0]))),
  (131,(.fork 0 1 6 (.fork 1 2 7 (.fork 1 8 13 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.dead [11,1,8])) (.dead [8,13]) (.dead [13,1,2])) (.dead [2,7]) (.dead [7,1])) (.dead [1,6]) (.dead [6,0]))),
  (133,(.fork 0 1 6 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 2 3 8 (.fork 7 3 13 (.fork 12 3 10 (.fork 7 9 11 (.dead [12,9]) (.dead [9,11,1]) (.dead [11,1,2,3])) (.dead [7,3,10]) (.dead [10,12])) (.dead [2,3,13]) (.dead [13,7])) (.dead [3,8]) (.dead [8,2]))) (.dead [1,6]) (.dead [6,0]))),
  (134,(.fork 1 2 7 (.fork 2 3 8 (.fork 12 3 10 (.fork 12 9 5 (.dead [12,9]) (.fork 6 14 5 (.dead [6,14]) (.fork 1 14 11 (.dead [1,2,9,5]) (.dead [14,11]) (.dead [11,1,2,3])) (.dead [9,5,6])) (.dead [5,12,3])) (.dead [1,2,3,10]) (.dead [10,12])) (.dead [3,8]) (.dead [8,2])) (.dead [2,7]) (.dead [7,1]))),
  (135,(.fork 0 1 6 (.fork 1 2 7 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 2 3 8 (.dead [11,1,2,3]) (.dead [3,8]) (.dead [8,2]))) (.dead [2,7]) (.dead [7,1])) (.dead [1,6]) (.dead [6,0])))
]
theorem bucket6_checked : bucket6.all (fun z => check z.1 id z.2)=true := by decide

def bucket7 : List (Nat × Cert) := [
  (137,(.fork 0 1 6 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 1 8 13 (.dead [11,1,8]) (.dead [8,13]) (.fork 7 3 13 (.fork 12 3 10 (.fork 3 4 9 (.dead [12,3,4]) (.dead [4,9]) (.dead [9,3])) (.dead [7,3,10]) (.dead [10,12])) (.dead [3,13,1]) (.dead [13,7])))) (.dead [1,6]) (.dead [6,0]))),
  (139,(.fork 0 1 6 (.fork 1 2 7 (.fork 1 8 13 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.dead [11,1,8])) (.dead [8,13]) (.dead [13,1,2])) (.dead [2,7]) (.dead [7,1])) (.dead [1,6]) (.dead [6,0]))),
  (143,(.fork 0 1 6 (.fork 1 2 7 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 2 3 8 (.dead [11,1,2,3]) (.dead [3,8]) (.dead [8,2]))) (.dead [2,7]) (.dead [7,1])) (.dead [1,6]) (.dead [6,0]))),
  (149,(.fork 0 1 6 (.fork 10 4 5 (.dead [10,4]) (.fork 12 9 5 (.dead [12,9]) (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 7 9 11 (.dead [7,9,5]) (.dead [9,5,0,1]) (.fork 7 3 13 (.dead [11,7,3]) (.fork 2 3 8 (.dead [2,3,13]) (.dead [3,8]) (.dead [8,2])) (.dead [13,7])))) (.dead [4,5,12])) (.dead [5,10])) (.dead [1,6]) (.dead [6,0]))),
  (150,(.fork 10 4 5 (.dead [10,4]) (.fork 12 9 5 (.dead [12,9]) (.fork 6 14 5 (.dead [6,14]) (.fork 1 2 7 (.fork 1 14 11 (.dead [1,2,9,5]) (.dead [14,11]) (.fork 2 3 8 (.dead [11,1,2,3]) (.dead [3,8]) (.dead [8,2]))) (.dead [2,7]) (.dead [7,1])) (.dead [9,5,6])) (.dead [4,5,12])) (.dead [5,10]))),
  (151,(.fork 0 1 6 (.fork 10 4 5 (.dead [10,4]) (.fork 12 9 5 (.dead [12,9]) (.fork 1 2 7 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 2 3 8 (.dead [11,1,2,3]) (.dead [3,8]) (.dead [8,2]))) (.dead [2,7]) (.dead [7,1])) (.dead [4,5,12])) (.dead [5,10])) (.dead [1,6]) (.dead [6,0])))
]
theorem bucket7_checked : bucket7.all (fun z => check z.1 id z.2)=true := by decide

def bucket8 : List (Nat × Cert) := [
  (155,(.fork 0 1 6 (.fork 10 4 5 (.dead [10,4]) (.fork 1 2 7 (.fork 1 8 13 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.dead [11,1,8])) (.dead [8,13]) (.dead [13,1,2])) (.dead [2,7]) (.dead [7,1])) (.dead [5,10])) (.dead [1,6]) (.dead [6,0]))),
  (158,(.fork 10 4 5 (.dead [10,4]) (.fork 1 2 7 (.fork 2 3 8 (.fork 3 4 9 (.dead [1,2,3,4,5]) (.dead [4,9]) (.dead [9,3])) (.dead [3,8]) (.dead [8,2])) (.dead [2,7]) (.dead [7,1])) (.dead [5,10]))),
  (159,(.fork 0 1 6 (.fork 10 4 5 (.dead [10,4]) (.fork 1 2 7 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 2 3 8 (.dead [11,1,2,3]) (.dead [3,8]) (.dead [8,2]))) (.dead [2,7]) (.dead [7,1])) (.dead [5,10])) (.dead [1,6]) (.dead [6,0]))),
  (191,(.fork 0 1 6 (.fork 0 11 5 (.dead [0,11]) (.dead [11,5]) (.fork 10 4 5 (.dead [10,4]) (.fork 1 2 7 (.dead [4,5,0,1,2]) (.dead [2,7]) (.dead [7,1])) (.dead [5,10]))) (.dead [1,6]) (.dead [6,0])))
]
theorem bucket8_checked : bucket8.all (fun z => check z.1 id z.2)=true := by decide
end FCSSWSix
