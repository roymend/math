import TensorFrontier.Certificate

/-! Exact certificate for order 5. Generated integer data. -/
namespace TensorFrontier.Polygon.Cert

def script2 : Script :=
  [(600407, .product (.dia 0 1) (.tri 3 4 2)),
   (600407, .product (.dia 0 4) (.tri 2 1 3)),
   (12825237, .product (.edge 0 2) (.row 1)),
   (12825237, .product (.edge 0 3) (.row 4)),
   (74627, .product (.dia 0 2) (.opp 3 false)),
   (74627, .product (.dia 0 3) (.opp 2 true)),
   (3667028, .product (.row 0) (.opp 1 true)),
   (3667028, .product (.row 0) (.opp 4 false)),
   (11054545, .product (.row 0) (.tri 1 2 0)),
   (11054545, .product (.row 0) (.tri 4 3 0)),
   (59351967, .product (.opp 0 false) (.opp 1 true)),
   (59351967, .product (.opp 0 true) (.opp 4 false)),
   (10298236, .product (.tri 0 1 4) (.tri 0 1 4)),
   (10298236, .product (.tri 0 4 1) (.tri 0 4 1)),
   (104211940, .ptolemy 0 1 2 3),
   (104211940, .ptolemy 0 4 3 2),
   (5681411, .midpoint 0 1 2 3),
   (5681411, .midpoint 0 4 3 2)]

def pad2 : Padding :=
  [(2000001, 26),
   (999996, 27),
   (999996, 28),
   (2000002, 29),
   (999996, 33),
   (999996, 34),
   (1999998, 38),
   (1999996, 39),
   (2000000, 52),
   (2000004, 53),
   (2000006, 58)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem valid2 : Valid 2 script2 pad2 := by decide +kernel

end TensorFrontier.Polygon.Cert
