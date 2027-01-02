/- Frozen direct proof trees, three disjoint native-check shards. -/
import FCSSWSixChecker
namespace FCSSWSix
def bucket3 : List (Nat × Cert) := [
  (20,(.fork 10 4 5 (.dead [10,4]) (.fork 12 9 5 (.dead [12,9]) (.fork 6 14 5 (.dead [6,14]) (.fork 13 4 11 (.dead [13,4,5]) (.dead [14,11]) (.dead [11,13])) (.dead [9,5,6])) (.dead [4,5,12])) (.dead [5,10]))),
  (21,(.fork 0 1 6 (.fork 10 4 5 (.dead [10,4]) (.fork 12 9 5 (.dead [12,9]) (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 13 4 11 (.dead [13,4,5]) (.dead [9,5,0,1]) (.dead [11,13]))) (.dead [4,5,12])) (.dead [5,10])) (.dead [1,6]) (.dead [6,0]))),
  (22,(.fork 10 4 5 (.dead [10,4]) (.fork 12 9 5 (.dead [12,9]) (.fork 6 14 5 (.dead [6,14]) (.fork 13 4 11 (.dead [13,4,5]) (.dead [14,11]) (.dead [11,13])) (.dead [9,5,6])) (.dead [4,5,12])) (.dead [5,10]))),
  (23,(.fork 0 1 6 (.fork 10 4 5 (.dead [10,4]) (.fork 12 9 5 (.dead [12,9]) (.fork 1 2 7 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 13 4 11 (.dead [13,4,5]) (.dead [1,2,9,5]) (.dead [11,13]))) (.dead [2,7]) (.dead [7,1])) (.dead [4,5,12])) (.dead [5,10])) (.dead [1,6]) (.dead [6,0]))),
  (24,(.fork 10 4 5 (.dead [10,4]) (.fork 13 4 11 (.dead [13,4,5]) (.fork 6 14 5 (.dead [6,14]) (.dead [14,11]) (.fork 3 4 9 (.dead [3,4,5,6]) (.dead [4,9]) (.dead [9,3]))) (.dead [11,13])) (.dead [5,10]))),
  (25,(.fork 0 1 6 (.fork 10 4 5 (.dead [10,4]) (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 13 4 11 (.dead [13,4,5]) (.fork 3 4 9 (.dead [3,4,5,0,1]) (.dead [4,9]) (.dead [9,3])) (.dead [11,13]))) (.dead [5,10])) (.dead [1,6]) (.dead [6,0]))),
  (26,(.fork 10 4 5 (.dead [10,4]) (.fork 1 2 7 (.fork 13 4 11 (.dead [13,4,5]) (.fork 6 14 5 (.dead [6,14]) (.dead [14,11]) (.fork 3 4 9 (.dead [3,4,5,6]) (.dead [4,9]) (.dead [9,3]))) (.dead [11,13])) (.dead [2,7]) (.dead [7,1])) (.dead [5,10])))
]
theorem bucket3_checked : bucket3.all (fun z => check z.1 id z.2)=true := by decide

def bucket4 : List (Nat × Cert) := [
  (27,(.fork 0 1 6 (.fork 10 4 5 (.dead [10,4]) (.fork 1 2 7 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 13 4 11 (.dead [13,4,5]) (.dead [4,5,0,1,2]) (.dead [11,13]))) (.dead [2,7]) (.dead [7,1])) (.dead [5,10])) (.dead [1,6]) (.dead [6,0]))),
  (28,(.fork 10 4 5 (.dead [10,4]) (.fork 13 4 11 (.dead [13,4,5]) (.fork 6 14 5 (.dead [6,14]) (.dead [14,11]) (.fork 3 4 9 (.dead [3,4,5,6]) (.dead [4,9]) (.dead [9,3]))) (.dead [11,13])) (.dead [5,10]))),
  (29,(.fork 0 1 6 (.fork 10 4 5 (.dead [10,4]) (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 13 4 11 (.dead [13,4,5]) (.fork 3 4 9 (.dead [3,4,5,0,1]) (.dead [4,9]) (.dead [9,3])) (.dead [11,13]))) (.dead [5,10])) (.dead [1,6]) (.dead [6,0]))),
  (30,(.fork 10 4 5 (.dead [10,4]) (.fork 1 2 7 (.fork 13 4 11 (.dead [13,4,5]) (.fork 6 14 5 (.dead [6,14]) (.dead [14,11]) (.fork 3 4 9 (.dead [3,4,5,6]) (.dead [4,9]) (.dead [9,3]))) (.dead [11,13])) (.dead [2,7]) (.dead [7,1])) (.dead [5,10]))),
  (31,(.fork 0 1 6 (.fork 10 4 5 (.dead [10,4]) (.fork 1 2 7 (.fork 1 14 11 (.dead [0,1,14]) (.dead [14,11]) (.fork 13 4 11 (.dead [13,4,5]) (.dead [4,5,0,1,2]) (.dead [11,13]))) (.dead [2,7]) (.dead [7,1])) (.dead [5,10])) (.dead [1,6]) (.dead [6,0]))),
  (48,(.fork 0 11 5 (.dead [0,11]) (.dead [11,5]) (.fork 6 14 5 (.dead [6,14]) (.dead [14,5,0]) (.fork 12 9 5 (.dead [12,9]) (.dead [9,5,6]) (.fork 10 4 5 (.dead [10,4]) (.dead [4,5,12]) (.dead [5,10])))))),
  (49,(.fork 0 1 6 (.fork 0 11 5 (.dead [0,11]) (.dead [11,5]) (.fork 12 9 5 (.dead [12,9]) (.dead [9,5,0,1]) (.fork 10 4 5 (.dead [10,4]) (.dead [4,5,12]) (.dead [5,10])))) (.dead [1,6]) (.dead [6,0]))),
  (50,(.fork 0 11 5 (.dead [0,11]) (.dead [11,5]) (.fork 6 14 5 (.dead [6,14]) (.dead [14,5,0]) (.fork 12 9 5 (.dead [12,9]) (.dead [9,5,6]) (.fork 10 4 5 (.dead [10,4]) (.dead [4,5,12]) (.dead [5,10]))))))
]
theorem bucket4_checked : bucket4.all (fun z => check z.1 id z.2)=true := by decide

def bucket5 : List (Nat × Cert) := [
  (51,(.fork 0 1 6 (.fork 0 11 5 (.dead [0,11]) (.dead [11,5]) (.fork 12 9 5 (.dead [12,9]) (.dead [9,5,0,1]) (.fork 10 4 5 (.dead [10,4]) (.dead [4,5,12]) (.dead [5,10])))) (.dead [1,6]) (.dead [6,0]))),
  (53,(.fork 0 1 6 (.fork 0 11 5 (.dead [0,11]) (.dead [11,5]) (.fork 12 9 5 (.dead [12,9]) (.dead [9,5,0,1]) (.fork 10 4 5 (.dead [10,4]) (.dead [4,5,12]) (.dead [5,10])))) (.dead [1,6]) (.dead [6,0]))),
  (54,(.fork 0 11 5 (.dead [0,11]) (.dead [11,5]) (.fork 6 14 5 (.dead [6,14]) (.dead [14,5,0]) (.fork 12 9 5 (.dead [12,9]) (.dead [9,5,6]) (.fork 10 4 5 (.dead [10,4]) (.dead [4,5,12]) (.dead [5,10])))))),
  (55,(.fork 0 1 6 (.fork 0 11 5 (.dead [0,11]) (.dead [11,5]) (.fork 12 9 5 (.dead [12,9]) (.dead [9,5,0,1]) (.fork 10 4 5 (.dead [10,4]) (.dead [4,5,12]) (.dead [5,10])))) (.dead [1,6]) (.dead [6,0]))),
  (57,(.fork 0 1 6 (.fork 0 11 5 (.dead [0,11]) (.dead [11,5]) (.fork 10 4 5 (.dead [10,4]) (.fork 3 4 9 (.dead [3,4,5,0,1]) (.dead [4,9]) (.dead [9,3])) (.dead [5,10]))) (.dead [1,6]) (.dead [6,0]))),
  (59,(.fork 0 1 6 (.fork 0 11 5 (.dead [0,11]) (.dead [11,5]) (.fork 10 4 5 (.dead [10,4]) (.fork 1 2 7 (.dead [4,5,0,1,2]) (.dead [2,7]) (.dead [7,1])) (.dead [5,10]))) (.dead [1,6]) (.dead [6,0]))),
  (63,(.fork 0 1 6 (.fork 0 11 5 (.dead [0,11]) (.dead [11,5]) (.fork 10 4 5 (.dead [10,4]) (.fork 1 2 7 (.dead [4,5,0,1,2]) (.dead [2,7]) (.dead [7,1])) (.dead [5,10]))) (.dead [1,6]) (.dead [6,0])))
]
theorem bucket5_checked : bucket5.all (fun z => check z.1 id z.2)=true := by decide
end FCSSWSix
