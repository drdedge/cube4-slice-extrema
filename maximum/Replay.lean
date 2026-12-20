import Std

/- Exact subdivision replay at t = 27/100. Run with lake build and lake exe replay.
   This is a computation, separate from the kernel theorems in Maximum.lean. -/
namespace Bounds
abbrev Vec := Array Int
abbrev Cone := Array Vec
def indices := List.range 5
def edges := indices.flatMap fun i => (indices.filter (i < ·)).map (i, ·)
def signs : List Vec := (List.range 16).map fun n =>
  ((List.range 4).map fun i => if n.testBit (3-i) then (-1 : Int) else 1).toArray
def wall (s v : Vec) : Int :=
  s[0]! * v[0]! + s[1]! * v[1]! + s[2]! * v[2]! + s[3]! * v[3]! - v[4]!
def sumV (v w : Vec) : Vec := v.zipWith (· + ·) w
def scale (c : Int) (v : Vec) := v.map (c * ·)
def dist (v w : Vec) := (v.zipWith (fun x y => (x-y)*(x-y)) w).sum
def tuples : List (List Nat) := indices.flatMap fun i =>
  (indices.drop i).flatMap fun j => (indices.drop j).flatMap fun k =>
    (indices.drop k).map fun l => [i,j,k,l]
abbrev Matrix := Array (Array (Nat × Int))
def table (i j : Nat) : Matrix := Id.run do
  let mut rows := #[]
  for x in tuples do
    let n := x.count i
    let mut y := x
    let mut row := #[]
    let mut coeff : Int := 2^(4-n)
    for k in [:n+1] do
      let idx := tuples.idxOf (y.mergeSort (· ≤ ·))
      row := row.push (idx, coeff)
      coeff := coeff * (↑(n-k) : Int) / (↑(k+1) : Int)
      y := y.replace i j
    rows := rows.push row
  return rows
def tables := (indices.flatMap fun i => indices.map fun j => table i j).toArray
abbrev Triple := Int × Int × Int
def plus (x y : Triple) : Triple := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
def times (k : Int) (x : Triple) : Triple := (k*x.1,k*x.2.1,k*x.2.2)
def split (net : Array Triple) (i j : Nat) :=
  tables[5*i+j]!.map fun row => row.foldl (fun x e => plus x (times e.2 net[e.1]!)) (0,0,0)
def eval (ss : List Vec) (v : Vec) (bound : Int) : Triple :=
  let a := v[0]!; let b := v[1]!; let c := v[2]!; let d := v[3]!; let t := v[4]!
  let h := 10000*t*t - 729*(a*a+b*b+c*c+d*d)
  let n := ss.foldl (fun r s => let u := wall s v; r + s[0]!*s[1]!*s[2]!*s[3]!*u*u*u) 0
  (48*27*bound*a*b*c*d - 10000000*t*n,h*c*d,h*a*a)
-- Fourth finite difference gives 24 times the symmetric polar form.
def polar (ss : List Vec) (v : Cone) (bound : Int) (x : List Nat) : Triple := Id.run do
  let mut r := (0,0,0)
  for mask in [1:16] do
    let mut w : Vec := #[0,0,0,0,0]
    let mut sign : Int := 1
    for i in [:4] do
      if mask.testBit i then
        w := sumV w v[x[i]!]!
        sign := -sign
    r := plus r (times sign (eval ss w bound))
  return r
def certified (net : Array Triple) : Bool := Id.run do
  if net.all (·.2.2 > 0) || net.all (·.2.2 < 0) || net.all (·.1 ≥ 0) then return true
  let mut low : Option (Int × Int) := none
  let mut high : Option (Int × Int) := none
  for (a,b,_) in net do
    if b == 0 then
      if a < 0 then return false
    else if b > 0 then
      if high.all (fun h => a*h.2 < b*h.1) then high := some (a,b)
    else
      if low.all (fun l => (-a)*l.2 > (-b)*l.1) then low := some (-a,-b)
  let (x,y) := low.getD (high.getD (0,1))
  return y > 0 && net.all (fun (a,b,_) => y*a ≥ x*b)
abbrev Stats := Nat × Nat × Nat
def combine (x y : Stats) : Stats := (x.1+y.1,x.2.1+y.2.1,max x.2.2 y.2.2)
def check (v : Cone) (net : Array Triple) : Nat → Option Stats
  | 0 => none
  | fuel+1 => do
    if certified net then return (0,1,0)
    let (i,j,_) := edges.foldl (fun best e =>
      let z := dist v[e.1]! v[e.2]!
      if z > best.2.2 then (e.1,e.2,z) else best) (0,1,(-1:Int))
    let w := sumV v[i]! v[j]!
    let vs := v.map (scale 2)
    let left ← check (vs.set! i w) (split net i j) fuel
    let right ← check (vs.set! j w) (split net j i) fuel
    let (c,n,d) := combine left right
    return (c,n+1,d+1)
def visit (v : Cone) (bound : Int) : Nat → Option Stats
  | 0 => none
  | fuel+1 => do
    let mut ss := []
    for s in signs do
      let h := v.map (wall s)
      let i := indices.foldl (fun k j => if h[j]! < h[k]! then j else k) 0
      let j := indices.foldl (fun k j => if h[j]! > h[k]! then j else k) 0
      if h[i]! < 0 && h[j]! > 0 then
        let w := sumV (scale h[j]! v[i]!) (scale (-h[i]!) v[j]!)
        let g := w.foldl (fun z x => Nat.gcd z x.natAbs) 0
        if g == 0 then failure
        let w := w.map (fun x => x / (g : Int))
        let left ← visit (v.set! i w) bound fuel
        let right ← visit (v.set! j w) bound fuel
        return combine left right
      if h[j]! > 0 then ss := s :: ss
    if ss.isEmpty then return (0,0,0)
    if ss.length == 5 && ss.all (fun s => (s.toList.filter (· == -1)).length ≤ 1) then
      return (0,0,0)
    if v.any (fun x => x[0]! ≤ 0) then failure
    let l := v.foldl (fun z x => Nat.lcm z x[0]!.toNat) 1
    let vs := v.map (fun x => scale ((l : Int) / x[0]!) x)
    let (_,n,d) ← check vs (tuples.map (polar ss vs bound)).toArray 32
    return (1,n,d)
def start : Cone := #[#[1,0,0,0,0],#[1,1,0,0,0],#[1,1,1,0,0],#[1,1,1,1,0],#[0,0,0,0,1]]
end Bounds
def main (args : List String) : IO UInt32 := do
  let bound ← match args with
    | [] => pure (120778 : Int)
    | ["--tamper"] => pure 120770
    | _ =>
      IO.eprintln "Usage: replay [--tamper]"
      return 64
  match Bounds.visit Bounds.start bound 128 with
  | none => IO.println "Unresolved subdivision"; return 1
  | some (c,n,d) =>
    IO.println s!"{c} cones, {n} nodes, depth {d}"
    if (c,n,d) != (2535,61823,28) then return 2
    return 0
