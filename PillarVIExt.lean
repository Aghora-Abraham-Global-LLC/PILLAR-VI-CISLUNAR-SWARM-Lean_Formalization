namespace PillarVIExt
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  aa : ∀ a b c, add (add a b) c = add a (add b c)
  ac : ∀ a b, add a b = add b a
  az : ∀ a, add a zero = a
  an : ∀ a, add a (neg a) = zero
  ma : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mc : ∀ a b, mul a b = mul b a
  mo : ∀ a, mul a one = a
  ld : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
private theorem za {R} (c : CRing R) (a : R) : c.add c.zero a = a := by rw [c.ac, c.az]
private theorem na {R} (c : CRing R) (a : R) : c.add (c.neg a) a = c.zero := by rw [c.ac, c.an]
private theorem om {R} (c : CRing R) (a : R) : c.mul c.one a = a := by rw [c.mc, c.mo]
private theorem rd {R} (c : CRing R) (a b d : R) :
    c.mul (c.add a b) d = c.add (c.mul a d) (c.mul b d) := by rw [c.mc, c.ld, c.mc d a, c.mc d b]
private theorem a_c {R} (c : CRing R) (a b : R) : c.add (c.add a b) (c.neg b) = a := by rw [c.aa, c.an, c.az]
private theorem a_c' {R} (c : CRing R) (a b : R) : c.add (c.add a (c.neg b)) b = a := by rw [c.aa, na c, c.az]
private theorem mzr {R} (c : CRing R) (a : R) : c.mul a c.zero = c.zero := by
  have h := c.ld a c.zero c.zero; rw [c.az] at h
  have h2 := congrArg (fun x => c.add x (c.neg (c.mul a c.zero))) h; rw [c.an, a_c c] at h2; exact h2.symm
private theorem mzl {R} (c : CRing R) (a : R) : c.mul c.zero a = c.zero := by rw [c.mc, mzr c]
private theorem mnr {R} (c : CRing R) (a b : R) : c.mul a (c.neg b) = c.neg (c.mul a b) := by
  have h := c.ld a b (c.neg b); rw [c.an, mzr c] at h
  have h2 := congrArg (c.add (c.neg (c.mul a b))) h; rw [c.az, ← c.aa, na c, za c] at h2; exact h2.symm
private theorem mnl {R} (c : CRing R) (a b : R) : c.mul (c.neg a) b = c.neg (c.mul a b) := by rw [c.mc, mnr c, c.mc b a]
private theorem nneg {R} (c : CRing R) (a : R) : c.neg (c.neg a) = a := by
  have h := congrArg (c.add a) (c.an (c.neg a)); rw [c.az, ← c.aa, c.an, za c] at h; exact h
private theorem nz {R} (c : CRing R) : c.neg c.zero = c.zero := by rw [← c.az (c.neg c.zero), c.ac, c.an]
private theorem nadd {R} (c : CRing R) (a b : R) : c.neg (c.add a b) = c.add (c.neg a) (c.neg b) := by
  have h : c.add (c.add a b) (c.add (c.neg a) (c.neg b)) = c.zero := by
    rw [← c.aa, c.aa a b, c.ac b (c.neg a), ← c.aa a (c.neg a), c.an, za c, c.an]
  have h2 := congrArg (c.add (c.neg (c.add a b))) h; rw [c.az, ← c.aa, na c, za c] at h2; exact h2.symm
structure Mat3 (R : Type) where
  a00 : R
  a01 : R
  a02 : R
  a10 : R
  a11 : R
  a12 : R
  a20 : R
  a21 : R
  a22 : R
def Mat3.id {R} (c : CRing R) : Mat3 R := ⟨c.one,c.zero,c.zero,c.zero,c.one,c.zero,c.zero,c.zero,c.one⟩
def Mat3.mul {R} (c : CRing R) (x y : Mat3 R) : Mat3 R :=
  let dot r0 r1 r2 c0 c1 c2 := c.add (c.add (c.mul r0 c0) (c.mul r1 c1)) (c.mul r2 c2)
  ⟨dot x.a00 x.a01 x.a02 y.a00 y.a10 y.a20, dot x.a00 x.a01 x.a02 y.a01 y.a11 y.a21, dot x.a00 x.a01 x.a02 y.a02 y.a12 y.a22, dot x.a10 x.a11 x.a12 y.a00 y.a10 y.a20, dot x.a10 x.a11 x.a12 y.a01 y.a11 y.a21, dot x.a10 x.a11 x.a12 y.a02 y.a12 y.a22, dot x.a20 x.a21 x.a22 y.a00 y.a10 y.a20, dot x.a20 x.a21 x.a22 y.a01 y.a11 y.a21, dot x.a20 x.a21 x.a22 y.a02 y.a12 y.a22⟩
def Mat3.det {R} (c : CRing R) (x : Mat3 R) : R :=
  let s a b := c.add a (c.neg b)
  c.add (s (c.mul x.a00 (s (c.mul x.a11 x.a22) (c.mul x.a12 x.a21))) (c.mul x.a01 (s (c.mul x.a10 x.a22) (c.mul x.a12 x.a20)))) (c.mul x.a02 (s (c.mul x.a10 x.a21) (c.mul x.a11 x.a20)))
def b4s1 {R} (c : CRing R) (t : R) : Mat3 R := ⟨c.neg t,c.one,c.zero,c.zero,c.one,c.zero,c.zero,c.zero,c.one⟩
def b4s2 {R} (c : CRing R) (t : R) : Mat3 R := ⟨c.one,c.zero,c.zero,t,c.neg t,c.one,c.zero,c.zero,c.one⟩
def b4s3 {R} (c : CRing R) (t : R) : Mat3 R := ⟨c.one,c.zero,c.zero,c.zero,c.one,c.zero,c.zero,t,c.neg t⟩
def b4s1i {R} (c : CRing R) (ti : R) : Mat3 R := ⟨c.neg ti,ti,c.zero,c.zero,c.one,c.zero,c.zero,c.zero,c.one⟩
def b4s2i {R} (c : CRing R) (ti : R) : Mat3 R := ⟨c.one,c.zero,c.zero,c.one,c.neg ti,ti,c.zero,c.zero,c.one⟩
def b4s3i {R} (c : CRing R) (ti : R) : Mat3 R := ⟨c.one,c.zero,c.zero,c.zero,c.one,c.zero,c.zero,c.one,c.neg ti⟩
theorem pillar_vi_ext_b4_det_s1 {R} (c : CRing R) (t : R) : Mat3.det c (b4s1 c t) = c.neg t := by simp only [Mat3.det, b4s1, mzr c, mzl c, c.mo, nz c, c.az]
theorem pillar_vi_ext_b4_det_s2 {R} (c : CRing R) (t : R) : Mat3.det c (b4s2 c t) = c.neg t := by simp only [Mat3.det, b4s2, mzr c, mzl c, c.mo, om c, nz c, c.az]
theorem pillar_vi_ext_b4_det_s3 {R} (c : CRing R) (t : R) : Mat3.det c (b4s3 c t) = c.neg t := by simp only [Mat3.det, b4s3, mzr c, mzl c, om c, nz c, c.az]
theorem pillar_vi_ext_b4_s1_inv_r {R} (c : CRing R) (t ti : R) (h : c.mul t ti = c.one) : Mat3.mul c (b4s1 c t) (b4s1i c ti) = Mat3.id c := by simp only [Mat3.mul, Mat3.id, b4s1, b4s1i, mzr c, mzl c, mnr c, mnl c, nneg c, om c, c.az, za c, h, na c]
theorem pillar_vi_ext_b4_s1_inv_l {R} (c : CRing R) (t ti : R) (h : c.mul t ti = c.one) : Mat3.mul c (b4s1i c ti) (b4s1 c t) = Mat3.id c := by
  have hi : c.mul ti t = c.one := by rw [c.mc]; exact h
  simp only [Mat3.mul, Mat3.id, b4s1, b4s1i, mzr c, mzl c, mnr c, mnl c, nneg c, om c, c.az, za c, hi, na c]
theorem pillar_vi_ext_b4_s2_inv_r {R} (c : CRing R) (t ti : R) (h : c.mul t ti = c.one) : Mat3.mul c (b4s2 c t) (b4s2i c ti) = Mat3.id c := by simp only [Mat3.mul, Mat3.id, b4s2, b4s2i, mzr c, mzl c, mnr c, mnl c, nneg c, om c, c.mo, c.az, za c, h, c.an, na c]
theorem pillar_vi_ext_b4_s2_inv_l {R} (c : CRing R) (t ti : R) (h : c.mul t ti = c.one) : Mat3.mul c (b4s2i c ti) (b4s2 c t) = Mat3.id c := by
  have hi : c.mul ti t = c.one := by rw [c.mc]; exact h
  simp only [Mat3.mul, Mat3.id, b4s2, b4s2i, mzr c, mzl c, mnr c, mnl c, nneg c, om c, c.mo, c.az, za c, hi, c.an, na c]
theorem pillar_vi_ext_b4_s3_inv_r {R} (c : CRing R) (t ti : R) (h : c.mul t ti = c.one) : Mat3.mul c (b4s3 c t) (b4s3i c ti) = Mat3.id c := by simp only [Mat3.mul, Mat3.id, b4s3, b4s3i, mzr c, mzl c, mnr c, mnl c, nneg c, om c, c.mo, c.az, za c, h, c.an]
theorem pillar_vi_ext_b4_s3_inv_l {R} (c : CRing R) (t ti : R) (h : c.mul t ti = c.one) : Mat3.mul c (b4s3i c ti) (b4s3 c t) = Mat3.id c := by
  have hi : c.mul ti t = c.one := by rw [c.mc]; exact h
  simp only [Mat3.mul, Mat3.id, b4s3, b4s3i, mzr c, mzl c, mnr c, mnl c, nneg c, om c, c.az, za c, hi, c.an]
def squierH {R} (c : CRing R) (s sb : R) : Mat3 R := ⟨c.add s sb,c.neg sb,c.zero,c.neg s,c.add s sb,c.neg sb,c.zero,c.neg s,c.add s sb⟩
def b4s1d {R} (c : CRing R) (tb : R) : Mat3 R := ⟨c.neg tb,c.zero,c.zero,c.one,c.one,c.zero,c.zero,c.zero,c.one⟩
def b4s2d {R} (c : CRing R) (tb : R) : Mat3 R := ⟨c.one,tb,c.zero,c.zero,c.neg tb,c.zero,c.zero,c.one,c.one⟩
def b4s3d {R} (c : CRing R) (tb : R) : Mat3 R := ⟨c.one,c.zero,c.zero,c.zero,c.one,tb,c.zero,c.zero,c.neg tb⟩
theorem pillar_vi_ext_b4_squier_1 {R} (c : CRing R) (s sb : R) (hs : c.mul s sb = c.one) :
    Mat3.mul c (Mat3.mul c (b4s1d c (c.mul sb sb)) (squierH c s sb)) (b4s1 c (c.mul s s)) = squierH c s sb := by
  have hs' : c.mul sb s = c.one := by rw [c.mc]; exact hs
  have h1 : c.mul (c.mul sb sb) s = sb := by rw [c.ma, hs', c.mo]
  have h2 : c.mul sb (c.mul s s) = s := by rw [← c.ma, hs', om c]
  have h3 : c.mul (c.mul sb sb) (c.mul s s) = c.one := by rw [c.ma, h2, hs']
  have h4 : c.mul (c.mul sb (c.mul sb sb)) (c.mul s s) = sb := by rw [c.ma, h3, c.mo]
  have h5 : c.mul (c.mul sb sb) (c.add s sb) = c.add sb (c.mul sb (c.mul sb sb)) := by rw [c.ld, h1, c.mc _ sb]
  have h6 : c.add (c.neg sb) (c.add s sb) = s := by rw [c.ac s sb, ← c.aa, na c, za c]
  simp only [Mat3.mul, b4s1d, squierH, b4s1, mzr c, mzl c, mnr c, mnl c, nneg c, om c, c.mo, c.az, za c, h5, c.mc (c.mul sb sb) sb, h6, nadd c, a_c' c, rd c, h2, h4, Mat3.mk.injEq, true_and, and_true]; rw [c.ac _ (c.neg s), a_c' c]
theorem pillar_vi_ext_b4_squier_2 {R} (c : CRing R) (s sb : R) (hs : c.mul s sb = c.one) :
    Mat3.mul c (Mat3.mul c (b4s2d c (c.mul sb sb)) (squierH c s sb)) (b4s2 c (c.mul s s)) = squierH c s sb := by
  have hs' : c.mul sb s = c.one := by rw [c.mc]; exact hs
  have h1 : c.mul (c.mul sb sb) s = sb := by rw [c.ma, hs', c.mo]
  have h2 : c.mul sb (c.mul s s) = s := by rw [← c.ma, hs', om c]
  have h3 : c.mul (c.mul sb sb) (c.mul s s) = c.one := by rw [c.ma, h2, hs']
  have h4 : c.mul (c.mul sb (c.mul sb sb)) (c.mul s s) = sb := by rw [c.ma, h3, c.mo]
  have h5 : c.mul (c.mul sb sb) (c.add s sb) = c.add sb (c.mul sb (c.mul sb sb)) := by rw [c.ld, h1, c.mc _ sb]
  have h6 : c.add (c.neg sb) (c.add s sb) = s := by rw [c.ac s sb, ← c.aa, na c, za c]
  have hM : Mat3.mul c (b4s2d c (c.mul sb sb)) (squierH c s sb) = ⟨s, c.mul sb (c.mul sb sb), c.neg (c.mul sb (c.mul sb sb)), sb, c.neg (c.add sb (c.mul sb (c.mul sb sb))), c.mul sb (c.mul sb sb), c.neg s, sb, s⟩ := by
    simp only [Mat3.mul, b4s2d, squierH, mzr c, mzl c, mnr c, mnl c, nneg c, om c, c.az, za c, h1, h5, c.mc (c.mul sb sb) sb, a_c c, h6, Mat3.mk.injEq, true_and, and_true]
    exact ⟨by rw [← c.aa, na c, za c], by rw [c.ac s sb, a_c c]⟩
  rw [hM]; simp only [Mat3.mul, b4s2, squierH, mzr c, mnr c, mnl c, nneg c, c.mo, c.az, za c, h2, h4, rd c, nadd c, a_c' c, na c, c.an, Mat3.mk.injEq, true_and]
  exact ⟨by rw [c.ac (c.neg s) (c.neg sb), ← c.aa, c.an, za c], c.ac sb s⟩
theorem pillar_vi_ext_b4_squier_3 {R} (c : CRing R) (s sb : R) (hs : c.mul s sb = c.one) :
    Mat3.mul c (Mat3.mul c (b4s3d c (c.mul sb sb)) (squierH c s sb)) (b4s3 c (c.mul s s)) = squierH c s sb := by
  have hs' : c.mul sb s = c.one := by rw [c.mc]; exact hs
  have h1 : c.mul (c.mul sb sb) s = sb := by rw [c.ma, hs', c.mo]
  have h2 : c.mul sb (c.mul s s) = s := by rw [← c.ma, hs', om c]
  have h3 : c.mul (c.mul sb sb) (c.mul s s) = c.one := by rw [c.ma, h2, hs']
  have h4 : c.mul (c.mul sb (c.mul sb sb)) (c.mul s s) = sb := by rw [c.ma, h3, c.mo]
  have h5 : c.mul (c.mul sb sb) (c.add s sb) = c.add sb (c.mul sb (c.mul sb sb)) := by rw [c.ld, h1, c.mc _ sb]
  have hM : Mat3.mul c (b4s3d c (c.mul sb sb)) (squierH c s sb) = ⟨c.add s sb, c.neg sb, c.zero, c.neg s, s, c.mul sb (c.mul sb sb), c.zero, sb, c.neg (c.add sb (c.mul sb (c.mul sb sb)))⟩ := by
    simp only [Mat3.mul, b4s3d, squierH, mzr c, mzl c, mnr c, mnl c, nneg c, om c, c.az, za c, h1, h5, a_c c, Mat3.mk.injEq, true_and, and_true]
    rw [← c.aa, na c, za c]
  rw [hM]; simp only [Mat3.mul, b4s3, squierH, mzr c, mzl c, mnr c, mnl c, nneg c, c.mo, c.az, za c, h2, h4, rd c, nadd c, Mat3.mk.injEq, true_and, and_true]
  rw [c.ac (c.neg s) (c.neg sb), ← c.aa, c.an, za c]
def polyAdd : List Bool → List Bool → List Bool
  | [], q => q | p, [] => p | a :: p, b :: q => xor a b :: polyAdd p q
def polyMul : List Bool → List Bool → List Bool
  | [], _ => [] | a :: p, q => let rest := false :: polyMul p q; if a then polyAdd q rest else rest
def polyParity : List Bool → Bool
  | [] => false | a :: p => xor a (polyParity p)
def shiftPow : Nat → List Bool → List Bool
  | 0, p => p | k + 1, p => false :: shiftPow k p
def crc24qBits : List Bool := (List.range 25).map (fun i => ((0x1864CFB >>> i) &&& 1) == 1)
private theorem parity_add : ∀ p q, polyParity (polyAdd p q) = xor (polyParity p) (polyParity q)
  | [], _ => by simp [polyAdd, polyParity]
  | _ :: _, [] => by simp [polyAdd, polyParity]
  | a :: p, b :: q => by simp [polyAdd, polyParity, parity_add p q]; cases a <;> cases b <;> cases polyParity p <;> cases polyParity q <;> rfl
private theorem parity_mul : ∀ p q, polyParity (polyMul p q) = (polyParity p && polyParity q)
  | [], _ => by simp [polyMul, polyParity]
  | a :: p, q => by cases a <;> simp [polyMul, polyParity, parity_add, parity_mul p q] <;> cases polyParity p <;> cases polyParity q <;> rfl
theorem pillar_vi_ext_crc24q_detects_all_odd (r e : List Bool) (he : polyParity e = true) : polyMul r crc24qBits ≠ e := by
  intro h; have hp := congrArg polyParity h; have hc : polyParity crc24qBits = false := by decide
  simp [parity_mul, hc, he] at hp
theorem pillar_vi_ext_crc24q_detects_all_single_bit (r : List Bool) (k : Nat) : polyMul r crc24qBits ≠ shiftPow k [true] := by
  apply pillar_vi_ext_crc24q_detects_all_odd; induction k with | zero => decide | succ _ ih => simpa [shiftPow, polyParity] using ih
def polyDeg1 : List Bool → Nat
  | [] => 0 | a :: p => match polyDeg1 p with | 0 => (if a then 1 else 0) | d + 1 => d + 2
private theorem polyAdd_comm : ∀ p q, polyAdd p q = polyAdd q p
  | [], [] => rfl | [], _ :: _ => rfl | _ :: _, [] => rfl
  | a :: p, b :: q => by simp [polyAdd, Bool.xor_comm a b, polyAdd_comm p q]
private theorem polyDeg1_add_zero_r : ∀ p q, polyDeg1 q = 0 → polyDeg1 (polyAdd p q) = polyDeg1 p
  | [], q, h => by simp [polyAdd, polyDeg1, h]
  | _ :: _, [], _ => rfl
  | a :: p, b :: q, h => by
    cases hq : polyDeg1 q with
    | zero => cases b <;> simp [polyDeg1, hq] at h; simp [polyAdd, polyDeg1, polyDeg1_add_zero_r p q hq]
    | succ _ => simp [polyDeg1, hq] at h
private theorem polyDeg1_add_of_lt : ∀ p q, polyDeg1 p < polyDeg1 q → polyDeg1 (polyAdd p q) = polyDeg1 q
  | [], _, _ => by simp [polyAdd]
  | _ :: _, [], h => by simp [polyDeg1] at h
  | a :: p, b :: q, h => by
    cases hq : polyDeg1 q with
    | zero =>
      cases b <;> cases a <;> cases hp : polyDeg1 p <;> simp [polyDeg1, hq, hp] at h
      simp [polyAdd, polyDeg1, hp, hq, polyDeg1_add_zero_r p q hq]
    | succ _ =>
      cases hp : polyDeg1 p with
      | zero => simp [polyAdd, polyDeg1, polyAdd_comm p q, polyDeg1_add_zero_r q p hp, hq]
      | succ _ =>
        have hlt : polyDeg1 p < polyDeg1 q := by simp [polyDeg1, hq, hp] at h; omega
        simp [polyAdd, polyDeg1, polyDeg1_add_of_lt p q hlt, hq]
private theorem polyDeg1_mul_zero : ∀ p g, polyDeg1 p = 0 → polyDeg1 (polyMul p g) = 0
  | [], _, _ => rfl
  | a :: p, g, h => by
    cases hp : polyDeg1 p with
    | zero => cases a <;> simp [polyDeg1, hp] at h; simp [polyMul, polyDeg1, polyDeg1_mul_zero p g hp]
    | succ _ => simp [polyDeg1, hp] at h
private theorem polyDeg1_mul_ge : ∀ r g, 0 < polyDeg1 r → 0 < polyDeg1 g → polyDeg1 g ≤ polyDeg1 (polyMul r g)
  | [], _, hr, _ => nomatch hr
  | a :: p, g, hr, hg => by
    cases hp : polyDeg1 p with
    | zero =>
      cases a <;> simp [polyDeg1, hp] at hr
      rw [polyMul]; simp only [ite_true]; rw [polyDeg1_add_zero_r g _ (by simp [polyDeg1, polyDeg1_mul_zero p g hp])]; exact Nat.le_refl _
    | succ _ =>
      have ih : polyDeg1 g ≤ polyDeg1 (polyMul p g) := polyDeg1_mul_ge p g (by omega) hg
      have hrest : polyDeg1 (false :: polyMul p g) = polyDeg1 (polyMul p g) + 1 := by cases hm : polyDeg1 (polyMul p g) <;> simp [polyDeg1, hm] at ih ⊢ <;> omega
      cases a with
      | false => simp [polyMul, hrest]; omega
      | true => simp [polyMul, polyDeg1_add_of_lt g (false :: polyMul p g) (by omega), hrest]; omega
private theorem polyDeg1_shiftPow : ∀ k b, 0 < polyDeg1 b → polyDeg1 (shiftPow k b) = k + polyDeg1 b
  | 0, _, _ => by simp [shiftPow]
  | k + 1, b, hb => by have ih := polyDeg1_shiftPow k b hb; cases hs : polyDeg1 (shiftPow k b) <;> simp [shiftPow, polyDeg1, hs] at ih ⊢ <;> omega
theorem pillar_vi_ext_crc24q_detects_all_bursts_le24 (k : Nat) (r b : List Bool) (hb0 : 0 < polyDeg1 b) (hble : polyDeg1 b ≤ 24) : polyMul r crc24qBits ≠ shiftPow k b := by
  induction k generalizing r with
  | zero =>
    intro h; have hc : polyDeg1 crc24qBits = 25 := by decide
    cases hr : polyDeg1 r with
    | zero => have hz := polyDeg1_mul_zero r crc24qBits hr; rw [h] at hz; simp [shiftPow] at hz; omega
    | succ _ => have hge := polyDeg1_mul_ge r crc24qBits (by omega) (by omega); rw [h, hc] at hge; simp [shiftPow] at hge; omega
  | succ k ih =>
    intro h; have hc : crc24qBits = true :: crc24qBits.tail := by decide
    cases r with
    | nil => simp [polyMul, shiftPow] at h
    | cons a r' => cases a with | true => rw [hc] at h; simp [polyMul, polyAdd, shiftPow] at h | false => simp [polyMul, shiftPow] at h; exact ih r' h
def sumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0 | n + 1, f => sumNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩
private theorem sumNat_congr : ∀ {n} {f g : Fin n → Nat}, (∀ i, f i = g i) → sumNat n f = sumNat n g
  | 0, _, _, _ => rfl | _ + 1, _, _, h => by simp only [sumNat, h]
private theorem sumNat_zero : ∀ {n} {f : Fin n → Nat}, (∀ i, f i = 0) → sumNat n f = 0
  | 0, _, _ => rfl | _ + 1, _, h => by unfold sumNat; rw [sumNat_zero (fun i => h i.castSucc), h]
private theorem sumNat_add : ∀ {n} (f g : Fin n → Nat), sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g
  | 0, _, _ => rfl | _ + 1, f, g => by simp [sumNat, sumNat_add (fun i => f i.castSucc) (fun i => g i.castSucc)]; omega
private theorem sumNat_mul_l : ∀ {n} (c : Nat) (f : Fin n → Nat), sumNat n (fun i => c * f i) = c * sumNat n f
  | 0, _, _ => by simp [sumNat] | _ + 1, c, f => by simp [sumNat, sumNat_mul_l c (fun i => f i.castSucc), Nat.mul_add]
private theorem sumNat_mul_r : ∀ {n} (f : Fin n → Nat) (c : Nat), sumNat n (fun i => f i * c) = sumNat n f * c
  | 0, _, _ => by simp [sumNat] | _ + 1, f, c => by simp [sumNat, sumNat_mul_r (fun i => f i.castSucc) c, Nat.add_mul]
private theorem sumNat_swap : ∀ {m n} (f : Fin m → Fin n → Nat), sumNat m (fun i => sumNat n (fun j => f i j)) = sumNat n (fun j => sumNat m (fun i => f i j))
  | _, 0, _ => by simp [sumNat, sumNat_zero] | m, n + 1, f => by simp [sumNat, sumNat_add, sumNat_swap (fun i (j : Fin n) => f i j.castSucc)]
private theorem sumNat_ite_eq : ∀ {n} (k c : Nat), k < n → sumNat n (fun j => if j.val = k then c else 0) = c
  | 0, _, _, hk => nomatch hk
  | n + 1, k, c, hk => by match Nat.decEq k n with | isTrue h => subst h; simp only [sumNat, ite_true]; rw [sumNat_zero (fun j => by simp [Nat.ne_of_lt j.isLt])]; exact Nat.zero_add c | isFalse h => simp [sumNat, Ne.symm h, sumNat_ite_eq k c (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) h)]
def mhReg {n : Nat} (adj : Fin n → Fin n → Bool) (i j : Fin n) : Nat := if i.val = j.val then 1 else if adj i j then 1 else 0
def matSqNat {n : Nat} (W : Fin n → Fin n → Nat) (i j : Fin n) : Nat := sumNat n (fun k => W i k * W k j)
theorem pillar_vi_ext_mh_reg_sym {n : Nat} (adj : Fin n → Fin n → Bool) (hsym : ∀ i j, adj i j = adj j i) (i j : Fin n) : mhReg adj i j = mhReg adj j i := by
  simp only [mhReg, hsym i j]; match Nat.decEq i.val j.val with | isTrue h => simp [h] | isFalse h => simp [h, Ne.symm h]
theorem pillar_vi_ext_mh_reg_self_loop_pos {n : Nat} (adj : Fin n → Fin n → Bool) (i : Fin n) : 0 < mhReg adj i i := by simp [mhReg]
theorem pillar_vi_ext_mh_reg_row_sum {n d : Nat} (adj : Fin n → Fin n → Bool) (hirr : ∀ i, adj i i = false) (hreg : ∀ i, sumNat n (fun j => if adj i j then 1 else 0) = d) (i : Fin n) : sumNat n (fun j => mhReg adj i j) = d + 1 := by
  have heq : ∀ j : Fin n, mhReg adj i j = (if j.val = i.val then 1 else 0) + (if adj i j then 1 else 0) := by intro j; match Nat.decEq i.val j.val with | isTrue h => have hji : j = i := Fin.ext h.symm; subst hji; simp [mhReg, hirr] | isFalse h => simp [mhReg, h, Ne.symm h]
  rw [sumNat_congr heq, sumNat_add, sumNat_ite_eq i.val 1 i.isLt, hreg i]; omega
theorem pillar_vi_ext_mh_reg_col_sum {n d : Nat} (adj : Fin n → Fin n → Bool) (hsym : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false) (hreg : ∀ i, sumNat n (fun j => if adj i j then 1 else 0) = d) (j : Fin n) : sumNat n (fun i => mhReg adj i j) = d + 1 := by
  rw [sumNat_congr (fun i => pillar_vi_ext_mh_reg_sym adj hsym i j)]; exact pillar_vi_ext_mh_reg_row_sum adj hirr hreg j
theorem pillar_vi_ext_mat_sq_row_sum {n D : Nat} (W : Fin n → Fin n → Nat) (hr : ∀ i, sumNat n (W i) = D) (i : Fin n) : sumNat n (fun j => matSqNat W i j) = D * D := by simp only [matSqNat]; rw [sumNat_swap, sumNat_congr (fun k => by rw [sumNat_mul_l, hr k]), sumNat_mul_r, hr i]
theorem pillar_vi_ext_mat_sq_col_sum {n D : Nat} (W : Fin n → Fin n → Nat) (hc : ∀ j, sumNat n (fun i => W i j) = D) (j : Fin n) : sumNat n (fun i => matSqNat W i j) = D * D := by simp only [matSqNat]; rw [sumNat_swap, sumNat_congr (fun k => by rw [sumNat_mul_r, hc k]), sumNat_mul_l, hc j]
def eulerQ (c5 c4 c3 c2 c1 c0 s k g : Int) : Int :=
  c5*(g*g*g*g*g) + c4*s*k*(g*g*g*g) + c3*s*s*k*k*(g*g*g) + c2*s*s*s*k*k*k*(g*g) + c1*s*s*s*s*k*k*k*k*g + c0*s*s*s*s*s*k*k*k*k*k
def diffQ (c5 c4 c3 c2 c1 s k x y : Int) : Int :=
  c5*(y*y*y*y + y*y*y*x + y*y*x*x + y*x*x*x + x*x*x*x) + c4*s*k*(y*y*y + y*y*x + y*x*x + x*x*x) + c3*s*s*k*k*(y*y + y*x + x*x) + c2*s*s*s*k*k*k*(y + x) + c1*s*s*s*s*k*k*k*k
private theorem mul_le_nn {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c ≤ b * d := Int.mul_le_mul h1 h2 hc (Int.le_trans ha h1)
private theorem mul_le_np {a b c : Int} (ha : a ≤ 0) (h : b ≤ c) : a * c ≤ a * b := by
  have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ -a by omega); rw [Int.neg_mul, Int.neg_mul] at this; omega
private theorem eulerQ_sub (c5 c4 c3 c2 c1 c0 s k x y : Int) : eulerQ c5 c4 c3 c2 c1 c0 s k y - eulerQ c5 c4 c3 c2 c1 c0 s k x = (y - x) * diffQ c5 c4 c3 c2 c1 s k x y := by
  simp [eulerQ, diffQ, Int.mul_sub, Int.mul_add, Int.mul_comm, Int.mul_left_comm]; omega
private theorem q_bounds {l r x y : Int} (hl : 0 ≤ l) (hx1 : l ≤ x) (hx2 : x ≤ r) (hy1 : l ≤ y) (hy2 : y ≤ r) :
    3*(l*l) ≤ y*y + y*x + x*x ∧ 4*(l*l*l) ≤ y*y*y + y*y*x + y*x*x + x*x*x ∧ y*y*y + y*y*x + y*x*x + x*x*x ≤ 4*(r*r*r) ∧ 5*(l*l*l*l) ≤ y*y*y*y + y*y*y*x + y*y*x*x + y*x*x*x + x*x*x*x := by
  have hx0 := Int.le_trans hl hx1; have hy0 := Int.le_trans hl hy1; have hl2 := Int.mul_nonneg hl hl; have hl3 := Int.mul_nonneg hl2 hl
  have xx_l := mul_le_nn hx1 hx1 hl hl; have xx_r := mul_le_nn hx2 hx2 hx0 hx0; have yy_l := mul_le_nn hy1 hy1 hl hl; have yy_r := mul_le_nn hy2 hy2 hy0 hy0; have yx_l := mul_le_nn hy1 hx1 hl hl; have yx_r := mul_le_nn hy2 hx2 hy0 hx0
  have y3_l := mul_le_nn yy_l hy1 hl2 hl; have y3_r := mul_le_nn yy_r hy2 (Int.mul_nonneg hy0 hy0) hy0; have y2x_l := mul_le_nn yy_l hx1 hl2 hl; have y2x_r := mul_le_nn yy_r hx2 (Int.mul_nonneg hy0 hy0) hx0
  have yx2_l := mul_le_nn yx_l hx1 hl2 hl; have yx2_r := mul_le_nn yx_r hx2 (Int.mul_nonneg hy0 hx0) hx0; have x3_l := mul_le_nn xx_l hx1 hl2 hl; have x3_r := mul_le_nn xx_r hx2 (Int.mul_nonneg hx0 hx0) hx0
  have a4 := mul_le_nn y3_l hy1 hl3 hl; have b4 := mul_le_nn y3_l hx1 hl3 hl; have c4 := mul_le_nn y2x_l hx1 hl3 hl; have d4 := mul_le_nn yx2_l hx1 hl3 hl; have e4 := mul_le_nn x3_l hx1 hl3 hl
  exact ⟨by omega, by omega, by omega, by omega⟩
private theorem mono_l (c5 c4 c3 c2 c1 c0 s a b k x y : Int) (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hc2 : c2 ≤ 0) (hs : 0 ≤ s) (ha : 0 ≤ a) (hk : 0 < k) (hx1 : k*a ≤ x) (hx2 : x ≤ k*b) (hxy : x < y) (hy2 : y ≤ k*b)
    (h4 : (c4 ≤ 0 ∧ 0 < c5*(5*a*a*a*a) + c4*s*(4*b*b*b) + c3*s*s*(3*a*a) + c2*s*s*s*(2*b) + c1*s*s*s*s) ∨ (0 ≤ c4 ∧ 0 < c5*(5*a*a*a*a) + c4*s*(4*a*a*a) + c3*s*s*(3*a*a) + c2*s*s*s*(2*b) + c1*s*s*s*s)) : eulerQ c5 c4 c3 c2 c1 c0 s k x < eulerQ c5 c4 c3 c2 c1 c0 s k y := by
  have hk0 := Int.le_of_lt hk; have hka := Int.mul_nonneg hk0 ha; have hy1 := Int.le_trans hx1 (Int.le_of_lt hxy)
  have ⟨h2l, h3l, h3r, h4l⟩ := q_bounds hka hx1 hx2 hy1 hy2
  have ht5 := Int.mul_le_mul_of_nonneg_left h4l hc5
  have ht3 := Int.mul_le_mul_of_nonneg_left h2l (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hc3 hs) hs) hk0) hk0)
  have hsk3 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hs hs) hs) hk0) hk0) hk0
  have ht2 := mul_le_np (Int.mul_nonpos_of_nonpos_of_nonneg hc2 hsk3) (show y + x ≤ 2*(k*b) by omega)
  have hsk := Int.mul_nonneg hs hk0; have hk4p : 0 < k*k*k*k := Int.mul_pos (Int.mul_pos (Int.mul_pos hk hk) hk) hk
  have hd : 0 < diffQ c5 c4 c3 c2 c1 s k x y := by
    cases h4 with
    | inl h =>
      have ht4 := mul_le_np (Int.mul_nonpos_of_nonpos_of_nonneg h.1 hsk) h3r
      have hpos := Int.mul_pos hk4p h.2
      simp only [diffQ] at *
      have hnorm : k*k*k*k*(c5*(5*a*a*a*a)+c4*s*(4*b*b*b)+c3*s*s*(3*a*a)+c2*s*s*s*(2*b)+c1*s*s*s*s) = c5*(5*(k*a*(k*a)*(k*a)*(k*a)))+c4*s*k*(4*(k*b*(k*b)*(k*b)))+c3*s*s*k*k*(3*(k*a*(k*a)))+c2*s*s*s*k*k*k*(2*(k*b))+c1*s*s*s*s*(k*k*k*k) := by simp [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      simp only [Int.mul_assoc] at ht2 ht3 ht4 ht5 hnorm hpos ⊢
      omega
    | inr h =>
      have ht4 := Int.mul_le_mul_of_nonneg_left h3l (Int.mul_nonneg h.1 hsk)
      have hpos := Int.mul_pos hk4p h.2
      simp only [diffQ] at *
      have hnorm : k*k*k*k*(c5*(5*a*a*a*a)+c4*s*(4*a*a*a)+c3*s*s*(3*a*a)+c2*s*s*s*(2*b)+c1*s*s*s*s) = c5*(5*(k*a*(k*a)*(k*a)*(k*a)))+c4*s*k*(4*(k*a*(k*a)*(k*a)))+c3*s*s*k*k*(3*(k*a*(k*a)))+c2*s*s*s*k*k*k*(2*(k*b))+c1*s*s*s*s*(k*k*k*k) := by simp [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      simp only [Int.mul_assoc] at ht2 ht3 ht4 ht5 hnorm hpos ⊢
      omega
  have hsub := eulerQ_sub c5 c4 c3 c2 c1 c0 s k x y; have hmp := Int.mul_pos (show 0 < y - x by omega) hd; omega
private theorem uniq_of_mono {f : Int → Int} {lo hi x y : Int} (hm : ∀ u v, lo ≤ u → u < v → v ≤ hi → f u < f v) (hx1 : lo ≤ x) (hx2 : x ≤ hi) (hy1 : lo ≤ y) (hy2 : y ≤ hi) (heq : f x = f y) : x = y := by
  match Int.lt_trichotomy x y with | Or.inl h => have := hm x y hx1 h hy2; omega | Or.inr (Or.inl h) => exact h | Or.inr (Or.inr h) => have := hm y x hy1 h hx2; omega
def fL1 (k g : Int) : Int := eulerQ 1000000000000000 (-(3000000000000000-12150584077905)) (3000000000000000-2*12150584077905) (-12150584077905) (2*12150584077905) (-12150584077905) 1000000 k g
def fL2 (k g : Int) : Int := eulerQ 1000000000000000 (3000000000000000-12150584077905) (3000000000000000-2*12150584077905) (-12150584077905) (-2*12150584077905) (-12150584077905) 1000000 k g
def fL3 (k g : Int) : Int := eulerQ 1000000000000000 (2000000000000000+12150584077905) (1000000000000000+2*12150584077905) (-(1000000000000000-12150584077905)) (-2*(1000000000000000-12150584077905)) (-(1000000000000000-12150584077905)) 100000000 k g
theorem pillar_vi_ext_l1_strict_mono_rat (k x y : Int) (hk : 0 < k) (h1 : k*150934 ≤ x) (hxy : x < y) (h2 : y ≤ k*150935) : fL1 k x < fL1 k y := mono_l _ _ _ _ _ _ _ 150934 150935 k x y (by decide) (by decide) (by decide) (by decide) (by decide) hk h1 (Int.le_trans (Int.le_of_lt hxy) h2) hxy h2 (Or.inl ⟨by decide, by decide⟩)
theorem pillar_vi_ext_l1_unique_rat (k x y : Int) (hk : 0 < k) (hx1 : k*150934 ≤ x) (hx2 : x ≤ k*150935) (hy1 : k*150934 ≤ y) (hy2 : y ≤ k*150935) (heq : fL1 k x = fL1 k y) : x = y := uniq_of_mono (fun u v hu hv hvv => pillar_vi_ext_l1_strict_mono_rat k u v hk hu hv hvv) hx1 hx2 hy1 hy2 heq
theorem pillar_vi_ext_l2_strict_mono_rat (k x y : Int) (hk : 0 < k) (h1 : k*167832 ≤ x) (hxy : x < y) (h2 : y ≤ k*167833) : fL2 k x < fL2 k y := mono_l _ _ _ _ _ _ _ 167832 167833 k x y (by decide) (by decide) (by decide) (by decide) (by decide) hk h1 (Int.le_trans (Int.le_of_lt hxy) h2) hxy h2 (Or.inr ⟨by decide, by decide⟩)
theorem pillar_vi_ext_l2_unique_rat (k x y : Int) (hk : 0 < k) (hx1 : k*167832 ≤ x) (hx2 : x ≤ k*167833) (hy1 : k*167832 ≤ y) (hy2 : y ≤ k*167833) (heq : fL2 k x = fL2 k y) : x = y := uniq_of_mono (fun u v hu hv hvv => pillar_vi_ext_l2_strict_mono_rat k u v hk hu hv hvv) hx1 hx2 hy1 hy2 heq
theorem pillar_vi_ext_l3_strict_mono_rat (k x y : Int) (hk : 0 < k) (h1 : k*99291206 ≤ x) (hxy : x < y) (h2 : y ≤ k*99291207) : fL3 k x < fL3 k y := mono_l _ _ _ _ _ _ _ 99291206 99291207 k x y (by decide) (by decide) (by decide) (by decide) (by decide) hk h1 (Int.le_trans (Int.le_of_lt hxy) h2) hxy h2 (Or.inr ⟨by decide, by decide⟩)
theorem pillar_vi_ext_l3_unique_rat (k x y : Int) (hk : 0 < k) (hx1 : k*99291206 ≤ x) (hx2 : x ≤ k*99291207) (hy1 : k*99291206 ≤ y) (hy2 : y ≤ k*99291207) (heq : fL3 k x = fL3 k y) : x = y := uniq_of_mono (fun u v hu hv hvv => pillar_vi_ext_l3_strict_mono_rat k u v hk hu hv hvv) hx1 hx2 hy1 hy2 heq
def lambdaRhoScaled (f a : Int) : Int := (2000 + 15 * (f - 70)) * (100000 + 400 * a + 3 * a * a)
theorem pillar_vi_ext_lambda_supermodular (f1 f2 a1 a2 : Int) (hf : f1 < f2) (ha0 : 0 ≤ a1) (ha : a1 < a2) : lambdaRhoScaled f1 a2 - lambdaRhoScaled f1 a1 < lambdaRhoScaled f2 a2 - lambdaRhoScaled f2 a1 := by
  have hd : (lambdaRhoScaled f2 a2 - lambdaRhoScaled f2 a1) - (lambdaRhoScaled f1 a2 - lambdaRhoScaled f1 a1) = 15 * (f2 - f1) * ((a2 - a1) * (400 + 3 * (a1 + a2))) := by simp [lambdaRhoScaled, Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]; omega
  have hp : 0 < 15 * (f2 - f1) * ((a2 - a1) * (400 + 3 * (a1 + a2))) := Int.mul_pos (Int.mul_pos (by decide) (by omega)) (Int.mul_pos (by omega) (by omega)); omega
end PillarVIExt
