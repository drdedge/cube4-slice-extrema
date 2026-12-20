namespace Cube4Maximum.Grid

/-- Outward rounding for an alternating sum. Each subtraction swaps the endpoints. -/
def bound (q : Nat) (r : Int) : List Nat → Int → Bool → Int
  | [], x, u => (max (100000000000000*x - 27*(if u then r else r+1)) 0)^q
  | a::v, x, u => bound q r v (x+a) u - bound q r v (x-a) (!u)

/-- A certificate is the lower endpoint of a square-root enclosure at scale 10¹². -/
def test (a b c d e r : Nat) (diag : Bool) : Bool :=
  let v := [a,b,c,d,e]
  let n := (a*a+b*b+c*c+d*d+e*e)*1000000000000000000000000
  let p : Int := 16*a*b*c*d*e
  let s := p*24*100000000000000^4*1000000000000
  let w := p*120*100000000000000^5
  decide (r*r ≤ n) && decide (n < (r+1)*(r+1)) &&
    (if diag then
      decide (121655*s < 100000*r*bound 4 r v 0 false) &&
      decide (100000*bound 5 r v 0 true < 64961*w)
    else
      decide (s < r*bound 4 r v 0 false) &&
      decide (100000*((r:Int)+1)*bound 4 r v 0 true < 121655*s) &&
      decide (64961*w < 100000*bound 5 r v 0 false) &&
      decide (100*bound 5 r v 0 true < 73*w))

end Cube4Maximum.Grid
