import SlabCheck
namespace Cube4Maximum.Subdivision

noncomputable def floorB (l S t : ℝ) :=
  1000*1000^3*(1000*l*((4*S+t*t)^2+16*S*(t*t))-2*t*(4*S+t*t)*(4*1000^2*S+l*l)) +
    (1100*1000*t-254*l)*(4*1000^2*S-l*l)^2

end Cube4Maximum.Subdivision
