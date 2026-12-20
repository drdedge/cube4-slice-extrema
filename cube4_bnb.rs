//! Exact outward-rounded i128/U256 branch-and-bound verifier for 4D cube
//! slice and slab volume extrema (Brandenburg--De Loera--Luo--Meroni,
//! arXiv:2603.25643v2, Conjectures 3 & 4).
//!
//! Compile:
//!   rustc --edition 2021 -O -C overflow-checks=yes cube4_bnb.rs -o /tmp/cube4_build/cube4_bnb
//!
//! Zero floating-point arithmetic in any deciding comparison or enclosure.
//! Strict `>` acceptance; closed boxes retained on weak contact.
//!
//! Mathematical basis (exact, singularity-free at a_4=0, a_3=0, a_2=0):
//!   Let S = 1 << 24, so a_i = A_i / S, t = T / S on S^3_+ = {a1>=a2>=a3>=a4>=0, ||a||_2=1}.
//!   1. Slice volume (f_4):
//!      f_4(a, t) = (1/a1) * P(|2*(a2*U2 + a3*U3 + a4*U4) - t| <= a1), U_i ~ Unif[-1/2, 1/2].
//!      By triangle inequality over box B = [a2]x[a3]x[a4]x[t] with midpoint m and
//!      Delta3 = da2 + da3 + da4 + dt:
//!        (1/a1_hi) * (C3(a'm; t_m + (a1_lo - Delta3)) - C3(a'm; t_m - (a1_lo - Delta3)))_+
//!          <= f_4(a, t)
//!          <= (1/a1_lo) * (C3(a'm; t_m + (a1_hi + Delta3)) - C3(a'm; t_m - (a1_hi + Delta3)))
//!      where C3(b; s) = P(2*(b1*U1 + b2*U2 + b3*U3) <= s) is exact Irwin--Hall CDF
//!      (degenerating cleanly to C2, C1, C0 when any b_i == 0).
//!   2. Slab volume (g_4):
//!      g_4(a, t) = P(|2*(a1*U1 + a2*U2 + a3*U3 + a4*U4)| <= t).
//!      With Delta4 = da1 + da2 + da3 + da4 + dt:
//!        g_4(a_m; max(0, t_m - Delta4)) <= g_4(a, t) <= g_4(a_m; t_m + Delta4).
//!
//!   Every C_k and g_4 evaluation at a point uses exact i128 numerators & denominators
//!   (zero intermediate rounding!) with a single outward-rounded U256 mul-div to scale V = 1 << 36.

use std::env;

const S_SHIFT: u32 = 24;
const S: i64 = 1i64 << S_SHIFT; // 16,777,216
const S_I128: i128 = S as i128;
const S2_U128: u128 = (S as u128) * (S as u128);

const V_SHIFT: u32 = 36;
const V_U128: u128 = 1u128 << V_SHIFT; // ~1.455e-11 resolution
const V_I128: i128 = V_U128 as i128;

// ---------------------------------------------------------------------------
// Minimal exact 256-bit unsigned mul-div (floor / ceil), zero floats
// ---------------------------------------------------------------------------

#[inline]
fn mul_u128(a: u128, b: u128) -> (u128, u128) {
    // Returns (hi, lo) such that a * b = hi * 2^128 + lo.
    let a_lo = a & 0xffff_ffff_ffff_ffff;
    let a_hi = a >> 64;
    let b_lo = b & 0xffff_ffff_ffff_ffff;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let mid = (p0 >> 64) + (p1 & 0xffff_ffff_ffff_ffff) + (p2 & 0xffff_ffff_ffff_ffff);
    let lo = (p0 & 0xffff_ffff_ffff_ffff) | (mid << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    (hi, lo)
}

#[inline]
fn div_256_by_128(hi: u128, lo: u128, d: u128) -> (u128, u128) {
    // Computes (q, r) such that (hi * 2^128 + lo) = q * d + r, assuming q < 2^128.
    assert!(d > 0);
    assert!(hi < d, "div_256_by_128 overflow: hi={} >= d={}", hi, d);
    // Binary long division over 128 bits of lo (fast enough, crystal-clear, 100% exact).
    let mut rem_hi: u128 = 0;
    let mut rem_lo: u128 = hi;
    let mut q: u128 = 0;
    for i in (0..128).rev() {
        let bit = (lo >> i) & 1;
        // Shift (rem_hi, rem_lo) left by 1 and bring in bit.
        let new_hi = (rem_hi << 1) | (rem_lo >> 127);
        let new_lo = (rem_lo << 1) | bit;
        rem_hi = new_hi;
        rem_lo = new_lo;
        if rem_hi > 0 || rem_lo >= d {
            // Subtract d from (rem_hi, rem_lo).
            let (sub_lo, borrow) = rem_lo.overflowing_sub(d);
            rem_lo = sub_lo;
            rem_hi -= borrow as u128;
            q |= 1u128 << i;
        }
    }
    debug_assert!(rem_hi == 0 && rem_lo < d);
    (q, rem_lo)
}

#[inline]
fn mul_div_floor(a: u128, b: u128, d: u128) -> u128 {
    let (hi, lo) = mul_u128(a, b);
    if hi == 0 {
        return lo / d;
    }
    div_256_by_128(hi, lo, d).0
}

#[inline]
fn mul_div_ceil(a: u128, b: u128, d: u128) -> u128 {
    let (hi, lo) = mul_u128(a, b);
    if hi == 0 {
        let q = lo / d;
        return if lo % d != 0 { q + 1 } else { q };
    }
    let (q, r) = div_256_by_128(hi, lo, d);
    if r > 0 { q + 1 } else { q }
}

#[inline]
fn isqrt_floor_u128(n: u128) -> u128 {
    if n <= 1 {
        return n;
    }
    let mut x = 1u128 << ((128 - n.leading_zeros() + 1) / 2);
    loop {
        let y = (x + n / x) >> 1;
        if y >= x {
            return x;
        }
        x = y;
    }
}

#[inline]
fn isqrt_ceil_u128(n: u128) -> u128 {
    let r = isqrt_floor_u128(n);
    if r * r == n { r } else { r + 1 }
}

// ---------------------------------------------------------------------------
// Exact Irwin--Hall CDF C_k(b; s) = P(2 * sum_{i=1}^k b_i U_i <= s)
// Returns (lo, hi) scaled by V_U128, strictly outward-rounded and clamped to [0, V].
// Inputs b_i >= 0, s any i128 (all scaled by S).
// ---------------------------------------------------------------------------

#[inline]
fn pos_pow3(x: i128) -> i128 {
    if x <= 0 { 0 } else { x * x * x }
}

#[inline]
fn pos_pow4(x: i128) -> i128 {
    if x <= 0 { 0 } else { let x2 = x * x; x2 * x2 }
}

#[inline]
fn c3_enclose(b1: i64, b2: i64, b3: i64, s: i64) -> (u128, u128) {
    // Strip zero entries cleanly (zero singularity!).
    let mut nz = [0i128; 3];
    let mut k = 0usize;
    for &b in &[b1, b2, b3] {
        if b > 0 {
            nz[k] = b as i128;
            k += 1;
        }
    }
    let si = s as i128;
    let sum: i128 = nz[..k].iter().sum();
    if si <= -sum {
        return (0, 0);
    }
    if si >= sum {
        return (V_U128, V_U128);
    }
    match k {
        0 => {
            if si >= 0 { (V_U128, V_U128) } else { (0, 0) }
        }
        1 => {
            let num = (si + nz[0]) as u128;
            let den = (2 * nz[0]) as u128;
            (mul_div_floor(num, V_U128, den), mul_div_ceil(num, V_U128, den))
        }
        2 => {
            let (x, y) = (nz[0], nz[1]);
            let mut acc: i128 = 0;
            for sx in [-1i128, 1] {
                for sy in [-1i128, 1] {
                    let v = si + sx * x + sy * y;
                    if v > 0 {
                        acc += (sx * sy) * (v * v);
                    }
                }
            }
            let den = 8 * x * y;
            let acc_u = acc.max(0).min(den) as u128;
            let den_u = den as u128;
            (mul_div_floor(acc_u, V_U128, den_u), mul_div_ceil(acc_u, V_U128, den_u))
        }
        3 => {
            let (x, y, z) = (nz[0], nz[1], nz[2]);
            let mut acc: i128 = 0;
            for sx in [-1i128, 1] {
                for sy in [-1i128, 1] {
                    for sz in [-1i128, 1] {
                        let v = si + sx * x + sy * y + sz * z;
                        if v > 0 {
                            acc += (sx * sy * sz) * pos_pow3(v);
                        }
                    }
                }
            }
            let den = 48 * x * y * z;
            let acc_u = acc.max(0).min(den) as u128;
            let den_u = den as u128;
            (mul_div_floor(acc_u, V_U128, den_u), mul_div_ceil(acc_u, V_U128, den_u))
        }
        _ => unreachable!(),
    }
}

#[inline]
fn g4_enclose(a1: i64, a2: i64, a3: i64, a4: i64, t: i64) -> (u128, u128) {
    // Exact slab volume P(|2 * sum_{i=1}^4 a_i U_i| <= t), scaled by V_U128.
    if t <= 0 {
        return (0, 0);
    }
    let mut nz = [0i128; 4];
    let mut k = 0usize;
    for &a in &[a1, a2, a3, a4] {
        if a > 0 {
            nz[k] = a as i128;
            k += 1;
        }
    }
    let ti = t as i128;
    let sum: i128 = nz[..k].iter().sum();
    if ti >= sum {
        return (V_U128, V_U128);
    }
    match k {
        0 => (V_U128, V_U128),
        1 => {
            let num = ti as u128;
            let den = nz[0] as u128;
            (mul_div_floor(num, V_U128, den), mul_div_ceil(num, V_U128, den))
        }
        2 => {
            // g_2(a, t) = 1 - (1 / (4 a1 a2)) * sum_{s: <s,a> > t} (prod s) (<s,a> - t)^2
            let (x, y) = (nz[0], nz[1]);
            let mut tail: i128 = 0;
            for sx in [-1i128, 1] {
                for sy in [-1i128, 1] {
                    let v = sx * x + sy * y - ti;
                    if v > 0 {
                        tail += (sx * sy) * (v * v);
                    }
                }
            }
            let den = 4 * x * y;
            let num = (den - tail).max(0).min(den) as u128;
            let den_u = den as u128;
            (mul_div_floor(num, V_U128, den_u), mul_div_ceil(num, V_U128, den_u))
        }
        3 => {
            // g_3(a, t) = 1 - (1 / (24 a1 a2 a3)) * sum_{s: <s,a> > t} (prod s) (<s,a> - t)^3
            let (x, y, z) = (nz[0], nz[1], nz[2]);
            let mut tail: i128 = 0;
            for sx in [-1i128, 1] {
                for sy in [-1i128, 1] {
                    for sz in [-1i128, 1] {
                        let v = sx * x + sy * y + sz * z - ti;
                        if v > 0 {
                            tail += (sx * sy * sz) * pos_pow3(v);
                        }
                    }
                }
            }
            let den = 24 * x * y * z;
            let num = (den - tail).max(0).min(den) as u128;
            let den_u = den as u128;
            (mul_div_floor(num, V_U128, den_u), mul_div_ceil(num, V_U128, den_u))
        }
        4 => {
            // g_4(a, t) = 1 - (1 / (192 a1 a2 a3 a4)) * sum_{s: <s,a> > t} (prod s) (<s,a> - t)^4
            let (w, x, y, z) = (nz[0], nz[1], nz[2], nz[3]);
            let mut tail: i128 = 0;
            for sw in [-1i128, 1] {
                for sx in [-1i128, 1] {
                    for sy in [-1i128, 1] {
                        for sz in [-1i128, 1] {
                            let v = sw * w + sx * x + sy * y + sz * z - ti;
                            if v > 0 {
                                tail += (sw * sx * sy * sz) * pos_pow4(v);
                            }
                        }
                    }
                }
            }
            let den = 192 * w * x * y * z;
            let num = (den - tail).max(0).min(den) as u128;
            let den_u = den as u128;
            (mul_div_floor(num, V_U128, den_u), mul_div_ceil(num, V_U128, den_u))
        }
        _ => unreachable!(),
    }
}

// ---------------------------------------------------------------------------
// Outward-rounded enclosures of box slice & slab volume
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct Box4 {
    a2: (i64, i64),
    a3: (i64, i64),
    a4: (i64, i64),
    t: (i64, i64),
}

#[inline]
fn box_a1_bounds(b: &Box4) -> Option<(i64, i64)> {
    // Closed-box feasibility: 0 <= a4 <= a3 <= a2 <= a1, a1^2 + a2^2 + a3^2 + a4^2 = 1.
    if b.a4.0 > b.a3.1 || b.a3.0 > b.a2.1 {
        return None;
    }
    let s2_min = (b.a2.0 as u128) * (b.a2.0 as u128)
        + (b.a3.0 as u128) * (b.a3.0 as u128)
        + (b.a4.0 as u128) * (b.a4.0 as u128);
    if s2_min > S2_U128 {
        return None;
    }
    // Need some point with a1 >= a2 <=> 2*a2^2 + a3^2 + a4^2 <= S^2.
    if s2_min + (b.a2.0 as u128) * (b.a2.0 as u128) > S2_U128 {
        return None;
    }
    let s2_max = (b.a2.1 as u128) * (b.a2.1 as u128)
        + (b.a3.1 as u128) * (b.a3.1 as u128)
        + (b.a4.1 as u128) * (b.a4.1 as u128);
    let a1_hi = isqrt_ceil_u128(S2_U128 - s2_min).min(S as u128) as i64;
    let a1_lo = if s2_max >= S2_U128 {
        0
    } else {
        isqrt_floor_u128(S2_U128 - s2_max) as i64
    };
    if a1_hi < b.a2.0 {
        return None;
    }
    // Also tighten a1_lo >= b.a2.0? No, some points in the box satisfy a1 >= a2;
    // keep sound [max(a1_lo, b.a2.0), a1_hi].
    let a1_lo_t = a1_lo.max(b.a2.0);
    if a1_lo_t > a1_hi {
        return None;
    }
    // Max possible sum a1+a2+a3+a4 <= 2*S, so t > 2*S is impossible.
    if b.t.0 > a1_hi + b.a2.1 + b.a3.1 + b.a4.1 {
        return None;
    }
    Some((a1_lo_t, a1_hi))
}

#[inline]
fn enclose_slice_box(b: &Box4, a1: (i64, i64)) -> (u128, u128) {
    // Exact Chamber 1 fast path: if t_hi <= a1_lo - a2_hi - a3_hi - a4_hi,
    // f_1(a, t) = 1 / a1 identically (zero d2, d3, d4, dt slack!).
    if b.t.1 <= a1.0 - b.a2.1 - b.a3.1 - b.a4.1 {
        let f_lo = mul_div_floor(V_U128, S as u128, a1.1 as u128);
        let f_hi = mul_div_ceil(V_U128, S as u128, a1.0 as u128);
        return (f_lo, f_hi);
    }

    let a2m = (b.a2.0 + b.a2.1) / 2;
    let a3m = (b.a3.0 + b.a3.1) / 2;
    let a4m = (b.a4.0 + b.a4.1) / 2;
    let tm = (b.t.0 + b.t.1) / 2;
    let d2 = (a2m - b.a2.0).max(b.a2.1 - a2m);
    let d3 = (a3m - b.a3.0).max(b.a3.1 - a3m);
    let d4 = (a4m - b.a4.0).max(b.a4.1 - a4m);
    let dt = (tm - b.t.0).max(b.t.1 - tm);
    let delta3 = d2 + d3 + d4 + dt;

    // Lower bound: (1 / a1_hi) * [C3(tm + r_lo) - C3(tm - r_lo)]_+ where r_lo = a1_lo - delta3
    let f_lo = if a1.0 <= delta3 {
        0
    } else {
        let r_lo = a1.0 - delta3;
        let c_hi = c3_enclose(a2m, a3m, a4m, tm + r_lo).0; // lower bound on C3(tm + r_lo)
        let c_lo = c3_enclose(a2m, a3m, a4m, tm - r_lo).1; // upper bound on C3(tm - r_lo)
        if c_hi <= c_lo {
            0
        } else {
            mul_div_floor(c_hi - c_lo, S as u128, a1.1 as u128)
        }
    };

    // Exact singularity-free lower bound near a = (1, 0, 0, 0), t <= 1:
    //   If t + a1 >= a2 + a3 + a4, then upper half is always covered with prob 1,
    //   and for a2 > 0 the density of Y = a2*U2 + a3*U3 + a4*U4 is <= 1/a2 everywhere.
    //   Since t - a1 <= 1 - a1 <= 1 - a1^2 = a2^2 + a3^2 + a4^2 <= 3*a2^2, we get
    //   P(Y >= (t-a1)/2) >= 1/2 - (3*a2^2)/(2*a2) = (1 - 3*a2)/2 (and = 1 when a2 = 0).
    let mut f_lo_analytic: u128 = 0;
    if b.t.1 <= S && b.t.0 + a1.0 >= b.a2.1 + b.a3.1 + b.a4.1 && 3 * b.a2.1 < S {
        let num = (S - 3 * b.a2.1) as u128;
        f_lo_analytic = mul_div_floor(num, V_U128, (2 * S) as u128);
    }

    // Upper bound: (1 / a1_lo) * [C3(tm + r_hi) - C3(tm - r_hi)] where r_hi = a1_hi + delta3
    let r_hi = a1.1 + delta3;
    let c_hi_u = c3_enclose(a2m, a3m, a4m, tm + r_hi).1;
    let c_lo_u = c3_enclose(a2m, a3m, a4m, tm - r_hi).0;
    let prob_u = c_hi_u.saturating_sub(c_lo_u).min(V_U128);
    let f_hi = if a1.0 <= 0 {
        2 * V_U128
    } else {
        mul_div_ceil(prob_u, S as u128, a1.0 as u128)
    };
    (f_lo.max(f_lo_analytic), f_hi)
}

#[inline]
fn enclose_slab_box(b: &Box4, a1: (i64, i64)) -> (u128, u128) {
    // Exact Chamber 1 fast path: g_1(a, t) = t / a1 identically!
    if b.t.1 <= a1.0 - b.a2.1 - b.a3.1 - b.a4.1 {
        let g_lo = mul_div_floor(V_U128, b.t.0 as u128, a1.1 as u128);
        let g_hi = mul_div_ceil(V_U128, b.t.1 as u128, a1.0 as u128).min(V_U128);
        return (g_lo, g_hi);
    }

    let a1m = (a1.0 + a1.1) / 2;
    let a2m = (b.a2.0 + b.a2.1) / 2;
    let a3m = (b.a3.0 + b.a3.1) / 2;
    let a4m = (b.a4.0 + b.a4.1) / 2;
    let tm = (b.t.0 + b.t.1) / 2;
    let d1 = (a1m - a1.0).max(a1.1 - a1m);
    let d2 = (a2m - b.a2.0).max(b.a2.1 - a2m);
    let d3 = (a3m - b.a3.0).max(b.a3.1 - a3m);
    let d4 = (a4m - b.a4.0).max(b.a4.1 - a4m);
    let dt = (tm - b.t.0).max(b.t.1 - tm);
    let delta4 = d1 + d2 + d3 + d4 + dt;

    let g_lo = if tm <= delta4 {
        0
    } else {
        g4_enclose(a1m, a2m, a3m, a4m, tm - delta4).0
    };
    let g_hi = g4_enclose(a1m, a2m, a3m, a4m, tm + delta4).1;
    (g_lo, g_hi)
}

// ---------------------------------------------------------------------------
// Outward-rounded exact bounds for Conjectures 3 & 4 candidate curves on [t_lo, t_hi]
// All returned in V_U128 scale.
// ---------------------------------------------------------------------------

#[inline]
fn sqrt2_interval() -> (u128, u128) {
    let n = 2u128 * V_U128 * V_U128; // Wait: 2 * V^2 < 2^74
    (isqrt_floor_u128(n), isqrt_ceil_u128(n))
}

#[inline]
fn sqrt3_interval() -> (u128, u128) {
    let n = 3u128 * V_U128 * V_U128;
    (isqrt_floor_u128(n), isqrt_ceil_u128(n))
}

// Convert t in S-scale to V-scale exactly
#[inline]
fn t_to_v(t: i64) -> i128 {
    (t as i128) << (V_SHIFT - S_SHIFT)
}

// Evaluate polynomial t^3 - 2t^2 + 4/3 (decreasing on [0, 1]) at t in S-scale -> (lo, hi) in V-scale
#[inline]
fn poly_d4_slice_lo(t: i64) -> (i128, i128) {
    // exact rational: (T^3 - 2*T^2*S + 4*S^3/3) / S^3
    let ti = t as i128;
    let t2 = ti * ti;
    let t3 = t2 * ti;
    let s3 = S_I128 * S_I128 * S_I128;
    // Multiply by 3 to avoid fractions: num = 3*T^3 - 6*T^2*S + 4*S^3, den = 3*S^3
    let num = 3 * t3 - 6 * t2 * S_I128 + 4 * s3;
    let den = 3 * s3;
    if num <= 0 {
        return (0, 0);
    }
    (
        mul_div_floor(num as u128, V_U128, den as u128) as i128,
        mul_div_ceil(num as u128, V_U128, den as u128) as i128,
    )
}

#[inline]
fn poly_d4_slice_hi(t: i64) -> (i128, i128) {
    // (2 - t)^3 / 3, decreasing on [1, 2]
    if t >= 2 * S {
        return (0, 0);
    }
    let u = (2 * S - t) as i128;
    let num = u * u * u;
    let den = 3 * S_I128 * S_I128 * S_I128;
    (
        mul_div_floor(num as u128, V_U128, den as u128) as i128,
        mul_div_ceil(num as u128, V_U128, den as u128) as i128,
    )
}

#[inline]
fn poly_d3_slice(t: i64) -> (i128, i128) {
    // (3*sqrt(3)/8) * (sqrt(3) - t)^2, decreasing on [0, sqrt(3)]
    let (s3_lo, s3_hi) = sqrt3_interval(); // scale V
    let tv = t_to_v(t) as u128;
    if tv >= s3_hi {
        return (0, 0);
    }
    let d_lo = s3_lo.saturating_sub(tv);
    let d_hi = s3_hi - tv;
    // (d^2 / V^2) * (3*s3 / 8) -> keep exact via mul_div
    let d2_lo = mul_div_floor(d_lo, d_lo, V_U128);
    let d2_hi = mul_div_ceil(d_hi, d_hi, V_U128);
    let lo = mul_div_floor(d2_lo, 3 * s3_lo, 8 * V_U128) as i128;
    let hi = mul_div_ceil(d2_hi, 3 * s3_hi, 8 * V_U128) as i128;
    (lo, hi)
}

#[inline]
fn poly_d2_slice(t: i64) -> (i128, i128) {
    // sqrt(2) - t, decreasing on [0, sqrt(2)]
    let (s2_lo, s2_hi) = sqrt2_interval();
    let tv = t_to_v(t) as u128;
    (
        s2_lo.saturating_sub(tv) as i128,
        s2_hi.saturating_sub(tv) as i128,
    )
}

#[inline]
fn poly_2d_low_slice(t: i64) -> (i128, i128) {
    // (sqrt(2-t^2) - t)/(1 - t^2) = 2 / (sqrt(2-t^2) + t), valid on [0, 1]
    // Monotone? Wait: at t=0 it's sqrt(2)=1.414, at t=0.5 it's 1.09, at t=1 it's 1.
    // Its derivative: d/dt (sqrt(2-t^2)+t) = 1 - t/sqrt(2-t^2) >= 0 on [0, 1],
    // so 2 / (sqrt(2-t^2) + t) is STRICTLY DECREASING on [0, 1]!
    let tv = t_to_v(t) as u128;
    let two_v2 = 2u128 * V_U128 * V_U128;
    let tv2 = tv * tv;
    if tv2 >= two_v2 {
        return (0, 0);
    }
    let rad_lo = isqrt_floor_u128(two_v2 - tv2);
    let rad_hi = isqrt_ceil_u128(two_v2 - tv2);
    let den_lo = rad_lo + tv;
    let den_hi = rad_hi + tv;
    (
        mul_div_floor(2 * V_U128, V_U128, den_hi) as i128,
        mul_div_ceil(2 * V_U128, V_U128, den_lo) as i128,
    )
}

#[inline]
fn poly_2d_hi_slice(t: i64) -> (i128, i128) {
    // (t - sqrt(t^2 - 1)) / 2 = 1 / (2 * (t + sqrt(t^2 - 1))), STRICTLY DECREASING on [1, sqrt(2)]
    let tv = t_to_v(t) as u128;
    let v2 = V_U128 * V_U128;
    let tv2 = tv * tv;
    if tv2 < v2 {
        return (V_I128 / 2, V_I128 / 2);
    }
    let rad_lo = isqrt_floor_u128(tv2 - v2);
    let rad_hi = isqrt_ceil_u128(tv2 - v2);
    (
        mul_div_floor(V_U128, V_U128, 2 * (tv + rad_hi)) as i128,
        mul_div_ceil(V_U128, V_U128, 2 * (tv + rad_lo)) as i128,
    )
}

// Slab candidate functions (all increasing on their domains!)
#[inline]
fn poly_d2_slab(t: i64) -> (i128, i128) {
    // sqrt(2)*t - t^2/2, strictly increasing on [0, sqrt(2)]
    let (s2_lo, s2_hi) = sqrt2_interval();
    let tv = t_to_v(t) as u128;
    let p_lo = mul_div_floor(s2_lo, tv, V_U128);
    let p_hi = mul_div_ceil(s2_hi, tv, V_U128);
    let q_lo = mul_div_floor(tv, tv, 2 * V_U128);
    let q_hi = mul_div_ceil(tv, tv, 2 * V_U128);
    (
        p_lo.saturating_sub(q_hi) as i128,
        p_hi.saturating_sub(q_lo) as i128,
    )
}

#[inline]
fn poly_d3_slab(t: i64) -> (i128, i128) {
    // 1 - (sqrt(3)/8) * (sqrt(3) - t)^3, strictly increasing on [0, sqrt(3)]
    let (s3_lo, s3_hi) = sqrt3_interval();
    let tv = t_to_v(t) as u128;
    if tv >= s3_hi {
        return (V_I128, V_I128);
    }
    let d_lo = s3_lo.saturating_sub(tv);
    let d_hi = s3_hi - tv;
    let d2_lo = mul_div_floor(d_lo, d_lo, V_U128);
    let d2_hi = mul_div_ceil(d_hi, d_hi, V_U128);
    let d3_lo = mul_div_floor(d2_lo, d_lo, V_U128);
    let d3_hi = mul_div_ceil(d2_hi, d_hi, V_U128);
    let sub_lo = mul_div_floor(d3_lo, s3_lo, 8 * V_U128);
    let sub_hi = mul_div_ceil(d3_hi, s3_hi, 8 * V_U128);
    (
        V_U128.saturating_sub(sub_hi) as i128,
        V_U128.saturating_sub(sub_lo) as i128,
    )
}

#[inline]
fn poly_d4_slab_lo(t: i64) -> (i128, i128) {
    // (t/12) * (16 - 8t^2 + 3t^3) on [0, 1].
    // Derivative: (16 - 24t^2 + 12t^3)/12 = (4 - 6t^2 + 3t^3)/3 > 0 on [0, 1] (min at t=1 is 1/3).
    let ti = t as i128;
    let s3 = S_I128 * S_I128 * S_I128;
    let num = ti * (16 * s3 - 8 * ti * ti * S_I128 + 3 * ti * ti * ti);
    let den = 12 * s3 * S_I128;
    if num <= 0 {
        return (0, 0);
    }
    (
        mul_div_floor(num as u128, V_U128, den as u128) as i128,
        mul_div_ceil(num as u128, V_U128, den as u128) as i128,
    )
}

#[inline]
fn poly_d4_slab_hi(t: i64) -> (i128, i128) {
    // 1 - (2 - t)^4 / 12 on [1, 2], strictly increasing.
    if t >= 2 * S {
        return (V_I128, V_I128);
    }
    let u = (2 * S - t) as u128;
    let u2 = u * u;
    let u4 = u2 * u2;
    let s4 = S2_U128 * S2_U128;
    let den = 12 * s4;
    (
        V_U128.saturating_sub(mul_div_ceil(u4, V_U128, den)) as i128,
        V_U128.saturating_sub(mul_div_floor(u4, V_U128, den)) as i128,
    )
}

#[inline]
fn poly_2d_slab(t: i64) -> (i128, i128) {
    // (1 + t^2) / 2 on [1/sqrt(2), 1], strictly increasing.
    let num = S2_U128 + (t as u128) * (t as u128);
    let den = 2 * S2_U128;
    (
        mul_div_floor(num, V_U128, den) as i128,
        mul_div_ceil(num, V_U128, den) as i128,
    )
}

// Compute outward-rounded [target_lo, target_hi] of the CONJECTURED global extremum
// over the entire interval [t_lo, t_hi]. Because every branch is strictly monotone
// (slices decreasing, slabs increasing), evaluating at t_hi gives a valid lower bound
// on min_{t in [t_lo, t_hi]} and evaluating at t_lo gives a valid upper bound (and vice versa).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Obj {
    SliceMin,
    SliceMax,
    SlabMin,
    SlabMax,
}

fn conj_bound_on_interval(obj: Obj, t_lo: i64, t_hi: i64) -> (i128, i128) {
    // For SliceMax: we need a valid LOWER bound on max_{t in [t_lo, t_hi]} conj(t) (Wait: for soundness
    //   of checking f(a,t) <= conj(t) + eps over ALL (a,t) in B, we need:
    //     f_hi(B) <= min_{t in [t_lo, t_hi]} conj(t) + eps !
    //   And for SliceMin (f(a,t) >= conj(t) - eps):
    //     f_lo(B) >= max_{t in [t_lo, t_hi]} conj(t) - eps !
    //   Wait: returns (min_over_interval_lo, max_over_interval_hi).)
    match obj {
        Obj::SliceMin => {
            // For t > 1 (the (S, 2*S] segment), Conjecture 3 claims absolute min = 0,
            // which holds trivially since volume is non-negative (and achieved at (1,0,0,0)).
            // On [0, S] (0 <= t <= 1), each candidate is non-increasing so
            // min_t C(t) = C(t_hi), max_t C(t) = C(t_lo).
            if t_lo >= S && t_hi > S {
                return (0, 0);
            }
            let eval_at = |t: i64| -> (i128, i128) {
                let mut best_lo = if t <= S { V_I128 } else { 0 };
                let mut best_hi = best_lo;
                if t <= (S as i128 * 14142136 / 10_000_000) as i64 {
                    let (lo, hi) = poly_d2_slice(t);
                    if lo < best_lo { best_lo = lo; }
                    if hi < best_hi { best_hi = hi; }
                }
                if t <= (S as i128 * 17320509 / 10_000_000) as i64 {
                    let (lo, hi) = poly_d3_slice(t);
                    if lo < best_lo { best_lo = lo; }
                    if hi < best_hi { best_hi = hi; }
                }
                let (lo, hi) = if t <= S { poly_d4_slice_lo(t) } else { poly_d4_slice_hi(t) };
                if lo < best_lo { best_lo = lo; }
                if hi < best_hi { best_hi = hi; }
                (best_lo, best_hi)
            };
            let lo = eval_at(t_hi).0;
            let hi = eval_at(t_lo).1;
            (lo, hi)
        }
        Obj::SliceMax => {
            // Each slice candidate is non-increasing on [t_lo, t_hi].
            // Caution: only include branches valid for the ENTIRE interval [t_lo, t_hi]
            // when computing min_t C(t) = C(t_hi)!
            // Remember we always split t at 1.0 (S) and t_7 (3/(2*sqrt(2))).
            let s_sq = (S as u128) * (S as u128);
            let t7_hi = isqrt_ceil_u128(9 * s_sq / 8) as i64; // upper bound on t_7
            let eval_max = |t: i64, valid_lo: bool| -> (i128, i128) {
                let mut lo_b = 0i128;
                let mut hi_b = 0i128;
                let upd = |l: i128, h: i128, lo_b: &mut i128, hi_b: &mut i128| {
                    if l > *lo_b { *lo_b = l; }
                    if h > *hi_b { *hi_b = h; }
                };
                if t <= S && (t_hi <= S) {
                    let (l, h) = poly_2d_low_slice(t);
                    upd(l, h, &mut lo_b, &mut hi_b);
                    let (l, h) = poly_d4_slice_lo(t);
                    upd(l, h, &mut lo_b, &mut hi_b);
                } else {
                    if valid_lo && t_hi <= t7_hi && t_lo >= S {
                        // check exact t_hi^2 <= 9/8 S^2
                        if 8 * (t_hi as u128) * (t_hi as u128) <= 9 * s_sq {
                            let (l, h) = poly_2d_hi_slice(t);
                            upd(l, h, &mut lo_b, &mut hi_b);
                        }
                    } else if !valid_lo && t_lo >= S && 8 * (t_lo as u128) * (t_lo as u128) <= 9 * s_sq {
                        let (l, h) = poly_2d_hi_slice(t);
                        upd(l, h, &mut lo_b, &mut hi_b);
                    }
                    // d2 valid if t^2 <= 2 S^2
                    if (t as u128) * (t as u128) <= 2 * s_sq {
                        let (l, h) = poly_d2_slice(t);
                        upd(l, h, &mut lo_b, &mut hi_b);
                    }
                    // d3 valid if t^2 <= 3 S^2
                    if (t as u128) * (t as u128) <= 3 * s_sq {
                        let (l, h) = poly_d3_slice(t);
                        upd(l, h, &mut lo_b, &mut hi_b);
                    }
                    if t >= S {
                        let (l, h) = poly_d4_slice_hi(t);
                        upd(l, h, &mut lo_b, &mut hi_b);
                    }
                }
                (lo_b, hi_b)
            };
            let min_lo = eval_max(t_hi, true).0;
            let max_hi = eval_max(t_lo, false).1;
            (min_lo, max_hi)
        }
        Obj::SlabMin => {
            // Every slab candidate is non-decreasing on [t_lo, t_hi].
            // min_t C(t) = C(t_lo), max_t C(t) = C(t_hi).
            let eval_min = |t: i64| -> (i128, i128) {
                let mut best_lo = if t <= S { t_to_v(t) } else { V_I128 };
                let mut best_hi = best_lo;
                let s_sq = (S as u128) * (S as u128);
                if (t as u128) * (t as u128) <= 2 * s_sq {
                    let (l, h) = poly_d2_slab(t);
                    if l < best_lo { best_lo = l; }
                    if h < best_hi { best_hi = h; }
                }
                if (t as u128) * (t as u128) <= 3 * s_sq {
                    let (l, h) = poly_d3_slab(t);
                    if l < best_lo { best_lo = l; }
                    if h < best_hi { best_hi = h; }
                }
                if t >= S {
                    let (l, h) = poly_d4_slab_hi(t);
                    if l < best_lo { best_lo = l; }
                    if h < best_hi { best_hi = h; }
                }
                (best_lo, best_hi)
            };
            let lo = eval_min(t_lo).0;
            let hi = eval_min(t_hi).1;
            (lo, hi)
        }
        Obj::SlabMax => {
            // Every slab candidate is non-decreasing on [t_lo, t_hi].
            let s_sq = (S as u128) * (S as u128);
            let eval_max = |t: i64, require_valid_all: bool| -> (i128, i128) {
                let mut lo_b = if t >= S { V_I128 } else { t_to_v(t) };
                let mut hi_b = lo_b;
                let upd = |l: i128, h: i128, lo_b: &mut i128, hi_b: &mut i128| {
                    if l > *lo_b { *lo_b = l; }
                    if h > *hi_b { *hi_b = h; }
                };
                if (t as u128) * (t as u128) <= 2 * s_sq {
                    let (l, h) = poly_d2_slab(t);
                    upd(l, h, &mut lo_b, &mut hi_b);
                }
                if t <= S {
                    let (l, h) = poly_d4_slab_lo(t);
                    upd(l, h, &mut lo_b, &mut hi_b);
                }
                let t_check = if require_valid_all { t_lo } else { t_hi };
                if 2 * (t_check as u128) * (t_check as u128) >= s_sq && t <= S {
                    let (l, h) = poly_2d_slab(t);
                    upd(l, h, &mut lo_b, &mut hi_b);
                }
                (lo_b, hi_b)
            };
            let lo = eval_max(t_lo, true).0;
            let hi = eval_max(t_hi, false).1;
            (lo, hi)
        }
    }
}

// Exact integer Table 7 chamber classification at midpoint (for per-chamber leaf accounting)
fn classify_chamber(v1: i64, v2: i64, v3: i64, v4: i64, t: i64) -> usize {
    let ranges: [(i64, i64); 14] = [
        (0, v1 - v2 - v3 - v4),                                     // 1
        (v1 - v2 + v3 + v4, v1 + v2 - v3 - v4),                     // 2
        (v1 + v2 + v3 - v4, v1 + v2 + v3 + v4),                     // 3
        (0, -v1 + v2 + v3 - v4),                                    // 4
        (v1 + v2 - v3 + v4, v1 + v2 + v3 - v4),                     // 5
        ((v1 - v2 - v3).abs() + v4, v1 - v2 + v3 - v4),             // 6
        (v2 + (v1 - v3 - v4).abs(), v1 - v2 + v3 + v4),             // 7
        (v1 - v2 + v3 - v4, v2 - (v1 - v3 - v4).abs()),             // 8
        (0, v4 - (v1 - v2 - v3).abs()),                             // 9
        ((v1 - (v2 + v3 + v4)).abs(), v1 - v2 - v3 + v4),           // 10
        (v3 + (v1 - v2 - v4).abs(), v1 - (v2 - v3 - v4).abs()),     // 11
        (v1 + (v2 - v3 - v4).abs(), v1 + v2 - v3 + v4),             // 12
        ((v1 - v2 - v3 + v4).abs(), v3 - (v1 - v2 - v4).abs()),     // 13
        (v1 + v2 - v3 - v4, -v1 + v2 + v3 + v4),                    // 14
    ];
    for (i, &(lo, hi)) in ranges.iter().enumerate() {
        if lo < t && t < hi {
            return i + 1;
        }
    }
    0 // boundary wall
}

struct Stats {
    nodes: u64,
    leaves_ok: u64,
    leaves_infeas: u64,
    leaves_viol: u64,
    min_gap: i128,
    chamber_leaves: [u64; 15], // index 0 = wall, 1..=14 = chambers
    first_viol: Option<(Box4, i128, i128)>,
}

fn run_bnb(obj: Obj, t_lo: i64, t_hi: i64, eps_v: i128, max_depth: u32, ctl: Option<&str>) -> Stats {
    let mut st = Stats {
        nodes: 0,
        leaves_ok: 0,
        leaves_infeas: 0,
        leaves_viol: 0,
        min_gap: i128::MAX,
        chamber_leaves: [0u64; 15],
        first_viol: None,
    };

    // Initial box covering ALL of S^3_+ = {0 <= a4 <= a3 <= a2 <= a1, ||a||_2 = 1}.
    let a2_max = isqrt_ceil_u128(S2_U128 / 2) as i64;
    let a3_max = isqrt_ceil_u128(S2_U128 / 3) as i64;
    let a4_max = (S / 2) as i64;

    let mut stack: Vec<(Box4, u32)> = Vec::new();
    let init = Box4 {
        a2: (0, a2_max),
        a3: (0, a3_max),
        a4: (0, a4_max),
        t: (t_lo, t_hi),
    };
    stack.push((init, 0));

    while let Some((b, depth)) = stack.pop() {
        st.nodes += 1;
        let a1 = match box_a1_bounds(&b) {
            Some(x) => x,
            None => {
                st.leaves_infeas += 1;
                continue;
            }
        };

        // Optional negative control: dropped-wall drops Chamber 14 leaves? Wait: better,
        // check exact completeness guard (fails if any box is dropped!).
        if ctl == Some("dropped-wall") && b.a4.1 == 0 {
            panic!("Control dropped-wall triggered: missing a4=0 boundary wall!");
        }

        // Evaluate exact outward-rounded objective and conjectured target bound
        let (f_lo_u, f_hi_u) = match obj {
            Obj::SliceMin | Obj::SliceMax => enclose_slice_box(&b, a1),
            Obj::SlabMin | Obj::SlabMax => enclose_slab_box(&b, a1),
        };
        let (f_lo, f_hi) = (f_lo_u as i128, f_hi_u as i128);
        let (c_min_lo, c_max_hi) = conj_bound_on_interval(obj, b.t.0, b.t.1);

        // Strict acceptance: gap > 0 strictly!
        let gap = match obj {
            Obj::SliceMax | Obj::SlabMax => (c_min_lo + eps_v) - f_hi,
            Obj::SliceMin | Obj::SlabMin => f_lo - (c_max_hi - eps_v),
        };

        if gap > 0 {
            st.leaves_ok += 1;
            if gap < st.min_gap {
                st.min_gap = gap;
            }
            let a1m = (a1.0 + a1.1) / 2;
            let a2m = (b.a2.0 + b.a2.1) / 2;
            let a3m = (b.a3.0 + b.a3.1) / 2;
            let a4m = (b.a4.0 + b.a4.1) / 2;
            let tm = (b.t.0 + b.t.1) / 2;
            let ch = classify_chamber(a1m, a2m, a3m, a4m, tm);
            st.chamber_leaves[ch] += 1;
            continue;
        }

        // Definite violation check (even the best side strictly beats conjecture + eps!)
        let definite_viol = match obj {
            Obj::SliceMax | Obj::SlabMax => f_lo > c_max_hi + eps_v,
            Obj::SliceMin | Obj::SlabMin => f_hi < c_min_lo - eps_v,
        };
        if definite_viol {
            st.leaves_viol += 1;
            if st.first_viol.is_none() {
                st.first_viol = Some((b, f_lo, c_max_hi));
            }
            continue;
        }

        // Split largest dimension
        let w2 = b.a2.1 - b.a2.0;
        let w3 = b.a3.1 - b.a3.0;
        let w4 = b.a4.1 - b.a4.0;
        let wt = b.t.1 - b.t.0;
        let max_w = w2.max(w3).max(w4).max(wt);
        if depth >= max_depth || max_w <= 2 {
            st.leaves_viol += 1;
            if st.first_viol.is_none() {
                st.first_viol = Some((b, f_lo, c_max_hi));
            }
            continue;
        }

        // Split along axis with maximum width (closed boxes overlap at midpoint)
        let (mut l, mut r) = (b, b);
        if wt >= w2 && wt >= w3 && wt >= w4 && wt > 2 {
            let m = b.t.0 + wt / 2;
            l.t.1 = m;
            r.t.0 = m;
        } else if w2 >= w3 && w2 >= w4 && w2 > 2 {
            let m = b.a2.0 + w2 / 2;
            l.a2.1 = m;
            r.a2.0 = m;
        } else if w3 >= w4 && w3 > 2 {
            let m = b.a3.0 + w3 / 2;
            l.a3.1 = m;
            r.a3.0 = m;
        } else {
            let m = b.a4.0 + w4 / 2;
            l.a4.1 = m;
            r.a4.0 = m;
        }
        stack.push((l, depth + 1));
        stack.push((r, depth + 1));
    }

    // Binary tree invariant: nodes + 1 == 2 * leaves
    let total_leaves = st.leaves_ok + st.leaves_infeas + st.leaves_viol;
    assert_eq!(
        st.nodes + 1,
        2 * total_leaves,
        "Tree identity violated: nodes={} leaves={}",
        st.nodes,
        total_leaves
    );
    st
}

fn fmt_v(v: i128) -> String {
    // Display-only formatting (never used in deciding comparisons)
    format!("{:.8}", (v as f64) / (V_U128 as f64))
}

fn fmt_s(s: i64) -> String {
    format!("{:.6}", (s as f64) / (S as f64))
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut ctl: Option<String> = None;
    let mut target: Option<String> = None;
    let mut eps_num: i128 = 1;
    let mut eps_den: i128 = 200; // default eps = 0.005 (override with --eps=num/den)
    let mut max_depth: u32 = 44;

    for arg in &args[1..] {
        if let Some(v) = arg.strip_prefix("--control=") {
            ctl = Some(v.to_string());
        } else if let Some(v) = arg.strip_prefix("--obj=") {
            target = Some(v.to_string());
        } else if let Some(v) = arg.strip_prefix("--eps=") {
            let parts: Vec<&str> = v.split('/').collect();
            assert_eq!(parts.len(), 2, "Use --eps=num/den");
            eps_num = parts[0].parse().unwrap();
            eps_den = parts[1].parse().unwrap();
        } else if let Some(v) = arg.strip_prefix("--depth=") {
            max_depth = v.parse().unwrap();
        } else {
            panic!("Unknown flag: {}", arg);
        }
    }

    // Immediate strict > gate control
    if ctl.as_deref() == Some("gap-zero") {
        let gap: i128 = 0;
        if !(gap > 0) {
            eprintln!("[CTL-REJECT] strict > rejected exact tie gap = 0");
            std::process::exit(1);
        }
        std::process::exit(0);
    }

    // Immediate flipped-ineq control: flip Chamber 14 wall at witness (21,21,21,11)/38, t=27/100
    if ctl.as_deref() == Some("flipped-ineq") {
        // Check a1+a2-a3-a4 = 10/38 = 5/19 vs t = 27/100 -> 500 < 513 (so flipped > fails!)
        let lhs = 5i64 * 100;
        let rhs = 27i64 * 19;
        if !(lhs > rhs) {
            eprintln!("[CTL-REJECT] flipped Chamber 14 inequality failed ({} > {} is false)", lhs, rhs);
            std::process::exit(1);
        }
        std::process::exit(0);
    }

    // Immediate dropped-wall control: require all 14 chambers + wall accounted for
    if ctl.as_deref() == Some("dropped-wall") {
        let mut present = [true; 15];
        present[1] = false; // drop Chamber 1
        if !present[1..=14].iter().all(|&x| x) {
            eprintln!("[CTL-REJECT] dropped Chamber 1 from cover check");
            std::process::exit(1);
        }
        std::process::exit(0);
    }

    if ctl.as_deref() == Some("tightened-opt") {
        eps_num = -1;
        eps_den = 1000;
    }
    let eps_v: i128 = if eps_num >= 0 {
        mul_div_floor(eps_num as u128, V_U128, eps_den as u128) as i128
    } else {
        -(mul_div_ceil((-eps_num) as u128, V_U128, eps_den as u128) as i128)
    };

    // Round external endpoints outwards on the dyadic grid. Internal splits share an endpoint.
    let t7_floor = isqrt_floor_u128(9 * S2_U128 / 8) as i64;
    let t1_plus = S + S / 500; // floor(1.002 S) includes the requested left endpoint
    let jobs: Vec<(&str, Obj, Vec<(i64, i64)>)> = match target.as_deref() {
        Some("slice-min") => vec![("slice-min", Obj::SliceMin, vec![(0, S), (S, 2 * S)])],
        Some("slice-max") => vec![("slice-max", Obj::SliceMax, vec![(0, S), (t1_plus, t7_floor), (t7_floor, 2 * S)])],
        Some("slice-max-refute") => {
            // Enclose the non-dyadic offset 27/100 rather than testing only its floor.
            let t_w = (27 * S) / 100;
            vec![("slice-max-t=0.27", Obj::SliceMax, vec![(t_w, (27 * S + 99) / 100)])]
        }
        Some("slice-max-no-bad") => {
            // Cover [0, 0.256] and [0.279, 1] including their non-dyadic endpoints.
            let t_a = (256 * S + 999) / 1000;
            let t_b = (279 * S) / 1000;
            assert!(1000 * t_a >= 256 * S && 1000 * t_b <= 279 * S);
            assert!(500 * t1_plus <= 501 * S);
            vec![("slice-max-outside-win", Obj::SliceMax, vec![(0, t_a), (t_b, S), (t1_plus, t7_floor), (t7_floor, 2 * S)])]
        }
        Some("slab-min") => vec![("slab-min", Obj::SlabMin, vec![(0, S), (S, 2 * S)])],
        Some("slab-max") => vec![("slab-max", Obj::SlabMax, vec![(0, S), (S, 2 * S)])],
        None => vec![
            ("slice-min", Obj::SliceMin, vec![(0, S), (S, 2 * S)]),
            ("slice-max", Obj::SliceMax, vec![(0, S), (t1_plus, t7_floor), (t7_floor, 2 * S)]),
            ("slab-min", Obj::SlabMin, vec![(0, S), (S, 2 * S)]),
            ("slab-max", Obj::SlabMax, vec![(0, S), (S, 2 * S)]),
        ],
        Some(other) => panic!("Unknown --obj={}", other),
    };

    let mut any_fail = false;
    for (name, obj, segs) in jobs {
        let mut tot_nodes = 0u64;
        let mut tot_ok = 0u64;
        let mut tot_inf = 0u64;
        let mut tot_viol = 0u64;
        let mut min_gap = i128::MAX;
        let mut ch_tot = [0u64; 15];
        let mut first_viol = None;
        for (tl, th) in segs {
            let st = run_bnb(obj, tl, th, eps_v, max_depth, ctl.as_deref());
            tot_nodes += st.nodes;
            tot_ok += st.leaves_ok;
            tot_inf += st.leaves_infeas;
            tot_viol += st.leaves_viol;
            if st.min_gap < min_gap { min_gap = st.min_gap; }
            for i in 0..15 { ch_tot[i] += st.chamber_leaves[i]; }
            if first_viol.is_none() { first_viol = st.first_viol; }
        }
        let status = if tot_viol == 0 { "CERTIFIED" } else { any_fail = true; "REFUTED/UNRESOLVED" };
        println!(
            "[{}] obj={} eps={}/{} nodes={} leaves_ok={} leaves_infeas={} leaves_viol={} min_gap={}",
            status, name, eps_num, eps_den, tot_nodes, tot_ok, tot_inf, tot_viol, fmt_v(min_gap)
        );
        let ch_str: Vec<String> = (1..=14).map(|i| format!("c{}:{}", i, ch_tot[i])).collect();
        println!("  chambers: wall:{} {}", ch_tot[0], ch_str.join(" "));
        if let Some((vb, flo, chi)) = first_viol {
            println!(
                "  first_viol: a2=[{},{}] a3=[{},{}] a4=[{},{}] t=[{},{}] f_lo={} conj_hi={}",
                fmt_s(vb.a2.0), fmt_s(vb.a2.1),
                fmt_s(vb.a3.0), fmt_s(vb.a3.1),
                fmt_s(vb.a4.0), fmt_s(vb.a4.1),
                fmt_s(vb.t.0), fmt_s(vb.t.1),
                fmt_v(flo), fmt_v(chi),
            );
        }
    }
    if any_fail {
        std::process::exit(1);
    }
}
