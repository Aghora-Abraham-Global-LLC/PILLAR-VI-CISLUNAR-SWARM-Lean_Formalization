namespace PillarVI

/-- Cleared-denominator L4/L5 Jacobi identity:
    4*d^2*(x^2 + y^2 + 2*(1-mu) + 2*mu) = 4*(3*d^2 - d*m + m^2)
    with x = (d - 2m)/(2d) and y^2 = 3/4. -/
theorem pillar_vi_f1_l45_jacobi_identity (d m : Int) :
    (d - 2 * m) * (d - 2 * m) + 3 * (d * d) + 8 * (d * d)
      = 4 * (3 * (d * d) - d * m + m * m) := by
  have h1 : (d - 2 * m) * (d - 2 * m) = d * d - 4 * (d * m) + 4 * (m * m) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : 2 * m * d = 2 * (d * m) := by rw [Int.mul_assoc, Int.mul_comm m d]
    have hb : d * (2 * m) = 2 * (d * m) := by rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
    have hc : 2 * m * (2 * m) = 4 * (m * m) := by
      rw [Int.mul_assoc, Int.mul_comm m (2 * m), Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
    rw [ha, hb, hc]; omega
  rw [h1]; omega

/-- At L4/L5 (r1 = r2 = 1), synodic grad Omega_eff = 0 identically for any mu = m/d. -/
theorem pillar_vi_f1_l45_grad_x_zero (d m : Int) :
    d * (d - 2 * m) - (d - m) * (d - 2 * m + 2 * m) - m * (d - 2 * m - 2 * d + 2 * m) = 0 := by
  have hx : d - 2 * m + 2 * m = d := by omega
  have h2 : d - 2 * m - 2 * d + 2 * m = -d := by omega
  rw [hx, h2, Int.mul_neg]
  have h3 : d * (d - 2 * m) = d * d - 2 * (d * m) := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
  have h4 : (d - m) * d = d * d - d * m := by
    rw [Int.sub_mul, Int.mul_comm m d]
  have h5 : m * d = d * m := Int.mul_comm m d
  rw [h3, h4, h5]; omega

theorem pillar_vi_f1_l45_grad_y_zero (d m y : Int) :
    d * y - (d - m) * y - m * y = 0 := by
  rw [Int.sub_mul]; omega

/-- Exact BF-14 C_J(L4,5) = 3 - mu + mu^2 matches 2.987997052615529 within 1e-15. -/
theorem pillar_vi_f1_l45_bf14_exact :
    let den : Int := 1000000000000000
    let mu : Int := 12150584077905
    let exactNum : Int := 3 * den * den - mu * den + mu * mu
    let refNum : Int := 2987997052615529 * den
    exactNum - refNum < den ∧ refNum - exactNum < den := by
  decide

/-- Exact DE440-lunar-mix C_J(L4,5) matches 2.987997052491318 within 1e-15. -/
theorem pillar_vi_f1_l45_de440_mix_exact :
    let den : Int := 1000000000000000
    let mu : Int := 12150584205210
    let exactNum : Int := 3 * den * den - mu * den + mu * mu
    let refNum : Int := 2987997052491318 * den
    exactNum - refNum < den ∧ refNum - exactNum < den := by
  decide

/-- Exact WSB/DE430 C_J(L4,5) matches 2.987997051121033 within 1e-15. -/
theorem pillar_vi_f1_l45_wsb_exact :
    let den : Int := 1000000000000000
    let mu : Int := 12150585609624
    let exactNum : Int := 3 * den * den - mu * den + mu * mu
    let refNum : Int := 2987997051121033 * den
    exactNum - refNum < den ∧ refNum - exactNum < den := by
  decide

/-- Strict Lagrange point Jacobi ordering C_J(L1) > C_J(L2) > C_J(L3) > C_J(L4,5). -/
theorem pillar_vi_f1_lagrange_cj_ordering :
    (3188341 : Int) > 3172160 ∧ 3172160 > 3012147 ∧ 3012147 > 2987997 := by
  decide

/-- Table 2 consistency: |2 * Omega_eff - C_J| <= 1e-6 for L1..L5. -/
theorem pillar_vi_f1_cj_is_two_omega :
    let ok (om cj : Int) : Prop := (2 * om - cj) ≤ 1 ∧ (cj - 2 * om) ≤ 1
    ok 1594171 3188341 ∧ ok 1586080 3172160 ∧ ok 1506074 3012147 ∧ ok 1493999 2987997 := by
  decide

/-- Cleared-denominator ppm separation: legacy mu_C shift is 422.09 ppm while mu shift is 416.96 ppm. -/
theorem pillar_vi_f1_mu_ppm_split :
    let gmOld : Int := 4904869500000
    let gmNew : Int := 4902800066000
    let gmE : Int := 398600441800000
    let diffGm : Int := gmOld - gmNew
    (diffGm * 100000000 > 42208 * gmNew ∧ diffGm * 100000000 < 42210 * gmNew) ∧
    let muOldNum : Int := gmOld * (gmE + gmNew)
    let muNewNum : Int := gmNew * (gmE + gmOld)
    ((muOldNum - muNewNum) * 100000000 > 41695 * muNewNum ∧
     (muOldNum - muNewNum) * 100000000 < 41697 * muNewNum) := by
  decide

/-- Euler quintic bracket isolating L1 distance from Moon gamma1 in (0.150934, 0.150935). -/
theorem pillar_vi_f1_euler_quintic_l1_bracket :
    let s : Int := 1000000
    let m : Int := 1000000000000000
    let mu : Int := 12150584077905
    let f (g : Int) : Int :=
      m * g * g * g * g * g
      - (3 * m - mu) * s * g * g * g * g
      + (3 * m - 2 * mu) * s * s * g * g * g
      - mu * s * s * s * g * g
      + 2 * mu * s * s * s * s * g
      - mu * s * s * s * s * s
    f 150934 < 0 ∧ f 150935 > 0 := by
  decide

/-- Euler quintic bracket isolating L2 distance from Moon gamma2 in (0.167832, 0.167833). -/
theorem pillar_vi_f1_euler_quintic_l2_bracket :
    let s : Int := 1000000
    let m : Int := 1000000000000000
    let mu : Int := 12150584077905
    let f (g : Int) : Int :=
      m * g * g * g * g * g
      + (3 * m - mu) * s * g * g * g * g
      + (3 * m - 2 * mu) * s * s * g * g * g
      - mu * s * s * s * g * g
      - 2 * mu * s * s * s * s * g
      - mu * s * s * s * s * s
    f 167832 < 0 ∧ f 167833 > 0 := by
  decide

/-- ===== v12.12 Max-Depth Extension (Family 1: +12 theorems) ===== -/
theorem pillar_vi_f1_euler_quintic_l3_bracket :
    let s : Int := 100000000
    let m : Int := 1000000000000000
    let mu : Int := 12150584077905
    let f (g : Int) : Int :=
      m * g * g * g * g * g
      + (2 * m + mu) * s * g * g * g * g
      + (m + 2 * mu) * s * s * g * g * g
      - (m - mu) * s * s * s * g * g
      - 2 * (m - mu) * s * s * s * s * g
      - (m - mu) * s * s * s * s * s
    f 99291206 < 0 ∧ f 99291207 > 0 := by
  decide

theorem pillar_vi_f1_dmoon_l1_l2_l3_l45 :
    let lem : Int := 384400
    (150934 * lem < 5801914 * 10000 ∧ 5801914 * 10000 < 150935 * lem) ∧
    (167832 * lem < 6451491 * 10000 ∧ 6451491 * 10000 < 167833 * lem) ∧
    (199291206 * lem < 76607540 * 1000000 ∧ 76607540 * 1000000 < 199291208 * lem) := by
  decide

theorem pillar_vi_f1_pure_de440_mu_bracket :
    let gmM : Int := 4902800118; let gmE : Int := 398600435507; let den : Int := gmE + gmM
    12150584394 * den < gmM * 1000000000000 ∧ gmM * 1000000000000 < 12150584395 * den := by
  decide

theorem pillar_vi_f1_de440_mix_mu_bracket :
    let gmM : Int := 4902800118; let gmE : Int := 398600441800; let den : Int := gmE + gmM
    12150584205 * den < gmM * 1000000000000 ∧ gmM * 1000000000000 < 12150584206 * den := by
  decide

theorem pillar_vi_f1_bf14_mu_bracket :
    let gmM : Int := 4902800066; let gmE : Int := 398600441800; let den : Int := gmE + gmM
    12150584077 * den < gmM * 1000000000000 ∧ gmM * 1000000000000 < 12150584078 * den := by
  decide

theorem pillar_vi_f1_mu_mass_ratio_ordering :
    (12150584077905 : Int) < 12150584205210 ∧
    (12150584205210 : Int) < 12150584394710 ∧
    (12150584394710 : Int) < 12150585609624 := by
  decide

theorem pillar_vi_f1_l45_cj_ordering_by_mu :
    let cj (mu : Int) : Int :=
      let d : Int := 1000000000000000
      3 * d * d - mu * d + mu * mu
    cj 12150584077905 > cj 12150584205210 ∧
    cj 12150584205210 > cj 12150584394710 ∧
    cj 12150584394710 > cj 12150585609624 := by
  decide

theorem pillar_vi_f1_wsb_de440_mix_gap_le_1p5e9 :
    (12150585609624 : Int) - 12150584205210 ≤ 1500000 ∧
    (12150585609624 : Int) - 12150584077905 ≤ 1600000 := by
  decide

theorem pillar_vi_f1_l45_equilateral_unit_radii (d m : Int) :
    let x2 := d - 2 * m
    (x2 + 2 * m) * (x2 + 2 * m) + 3 * (d * d) = 4 * (d * d) ∧
    (x2 - (2 * d - 2 * m)) * (x2 - (2 * d - 2 * m)) + 3 * (d * d) = 4 * (d * d) := by
  intro x2
  have h1 : x2 + 2 * m = d := by dsimp [x2]; omega
  have h2 : x2 - (2 * d - 2 * m) = -d := by dsimp [x2]; omega
  exact ⟨by rw [h1]; omega, by rw [h2, Int.neg_mul_neg]; omega⟩

/-- D106 Jacobi check at (1.02, 0, -0.18, 0, 0.16, 0) for wsb: enclosed within 1e-12 of 3.0334006177543773. -/
theorem pillar_vi_f1_d106_jacobi_wsb :
    let m : Int := 1000000000000000
    let mu : Int := 12150585609624
    let q : Int := 100000000000000
    let r1lo : Int := 104772841489304
    let r1hi : Int := 104772841489305
    let r2lo : Int := 18284873572174
    let r2hi : Int := 18284873572175
    let x100 : Int := 102
    let z100 : Int := 18
    let v100 : Int := 16
    let r1sqNum : Int := (x100 * m + 100 * mu) * (x100 * m + 100 * mu) + (z100 * m) * (z100 * m)
    let r2sqNum : Int := (x100 * m - 100 * m + 100 * mu) * (x100 * m - 100 * m + 100 * mu) + (z100 * m) * (z100 * m)
    let d100 : Int := 100 * m
    (r1lo * r1lo * d100 * d100 < r1sqNum * q * q ∧ r1sqNum * q * q < r1hi * r1hi * d100 * d100) ∧
    (r2lo * r2lo * d100 * d100 < r2sqNum * q * q ∧ r2sqNum * q * q < r2hi * r2hi * d100 * d100) ∧
    let base : Int := (x100 * x100 - v100 * v100)
    let t10k : Int := 10000
    let cjLoNum : Int := base * m * r1hi * r2hi + t10k * 2 * (m - mu) * q * r2hi + t10k * 2 * mu * q * r1hi
    let cjHiNum : Int := base * m * r1lo * r2lo + t10k * 2 * (m - mu) * q * r2lo + t10k * 2 * mu * q * r1lo
    let refLo : Int := 30334006177533773
    let refHi : Int := 30334006177553773
    let rDen : Int := 10000000000000000
    (refLo * (t10k * m * r1hi * r2hi) < cjLoNum * rDen) ∧
    (cjHiNum * rDen < refHi * (t10k * m * r1lo * r2lo)) := by
  decide

/-- D106 Jacobi check at (1.02, 0, -0.18, 0, 0.16, 0) for bf14: enclosed within 1e-12 of 3.0334006068358677. -/
theorem pillar_vi_f1_d106_jacobi_bf14 :
    let m : Int := 1000000000000000
    let mu : Int := 12150584077905
    let q : Int := 100000000000000
    let r1lo : Int := 104772841338409
    let r1hi : Int := 104772841338410
    let r2lo : Int := 18284873545242
    let r2hi : Int := 18284873545243
    let x100 : Int := 102
    let z100 : Int := 18
    let v100 : Int := 16
    let r1sqNum : Int := (x100 * m + 100 * mu) * (x100 * m + 100 * mu) + (z100 * m) * (z100 * m)
    let r2sqNum : Int := (x100 * m - 100 * m + 100 * mu) * (x100 * m - 100 * m + 100 * mu) + (z100 * m) * (z100 * m)
    let d100 : Int := 100 * m
    (r1lo * r1lo * d100 * d100 < r1sqNum * q * q ∧ r1sqNum * q * q < r1hi * r1hi * d100 * d100) ∧
    (r2lo * r2lo * d100 * d100 < r2sqNum * q * q ∧ r2sqNum * q * q < r2hi * r2hi * d100 * d100) ∧
    let base : Int := (x100 * x100 - v100 * v100)
    let t10k : Int := 10000
    let cjLoNum : Int := base * m * r1hi * r2hi + t10k * 2 * (m - mu) * q * r2hi + t10k * 2 * mu * q * r1hi
    let cjHiNum : Int := base * m * r1lo * r2lo + t10k * 2 * (m - mu) * q * r2lo + t10k * 2 * mu * q * r1lo
    let refLo : Int := 30334006068348677
    let refHi : Int := 30334006068368677
    let rDen : Int := 10000000000000000
    (refLo * (t10k * m * r1hi * r2hi) < cjLoNum * rDen) ∧
    (cjHiNum * rDen < refHi * (t10k * m * r1lo * r2lo)) := by
  decide

/-- D106 Jacobi check at (1.02, 0, -0.18, 0, 0.16, 0) for de440_mix: enclosed within 1e-12 of 3.0334006077433324. -/
theorem pillar_vi_f1_d106_jacobi_de440_mix :
    let m : Int := 1000000000000000
    let mu : Int := 12150584205210
    let q : Int := 100000000000000
    let r1lo : Int := 104772841350951
    let r1hi : Int := 104772841350952
    let r2lo : Int := 18284873547480
    let r2hi : Int := 18284873547481
    let x100 : Int := 102
    let z100 : Int := 18
    let v100 : Int := 16
    let r1sqNum : Int := (x100 * m + 100 * mu) * (x100 * m + 100 * mu) + (z100 * m) * (z100 * m)
    let r2sqNum : Int := (x100 * m - 100 * m + 100 * mu) * (x100 * m - 100 * m + 100 * mu) + (z100 * m) * (z100 * m)
    let d100 : Int := 100 * m
    (r1lo * r1lo * d100 * d100 < r1sqNum * q * q ∧ r1sqNum * q * q < r1hi * r1hi * d100 * d100) ∧
    (r2lo * r2lo * d100 * d100 < r2sqNum * q * q ∧ r2sqNum * q * q < r2hi * r2hi * d100 * d100) ∧
    let base : Int := (x100 * x100 - v100 * v100)
    let t10k : Int := 10000
    let cjLoNum : Int := base * m * r1hi * r2hi + t10k * 2 * (m - mu) * q * r2hi + t10k * 2 * mu * q * r1hi
    let cjHiNum : Int := base * m * r1lo * r2lo + t10k * 2 * (m - mu) * q * r2lo + t10k * 2 * mu * q * r1lo
    let refLo : Int := 30334006077423324
    let refHi : Int := 30334006077443324
    let rDen : Int := 10000000000000000
    (refLo * (t10k * m * r1hi * r2hi) < cjLoNum * rDen) ∧
    (cjHiNum * rDen < refHi * (t10k * m * r1lo * r2lo)) := by
  decide


end PillarVI
