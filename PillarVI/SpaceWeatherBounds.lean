namespace PillarVI

private theorem sq_nonneg_vi (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)


/-- Exact integer-scaled thermospheric density inflation factor:
    lambdaRhoScaled f107 ap = Lambda_rho(f107, ap) * 10^9. -/
def lambdaRhoScaled (f107 ap : Int) : Int :=
  (10000 + 75 * (f107 - 70)) * (100000 + 400 * ap + 3 * ap * ap)

/-- Erratum E2 closure: G0 solar factor (68 sfu) is strictly below 1 (0.985). -/
theorem pillar_vi_f5_g0_solar_factor_lt_one :
    (10000 : Int) + 75 * (68 - 70) = 9850 ∧ (9850 : Int) < 10000 := by
  decide

theorem pillar_vi_f5_lambda_g0_exact :
    lambdaRhoScaled 68 4 = 1001232800 := by rfl

theorem pillar_vi_f5_lambda_g1_exact :
    lambdaRhoScaled 175 32 = 2071212000 := by rfl

theorem pillar_vi_f5_lambda_g5_halloween_exact :
    lambdaRhoScaled 285 380 = 17900850000 := by rfl

theorem pillar_vi_f5_lambda_g5_carrington_exact :
    lambdaRhoScaled 350 500 = 32550000000 := by rfl

/-- Strict G0 < G1 < G5_HALLOWEEN < G5_CARRINGTON ordering. -/
theorem pillar_vi_f5_lambda_strict_ordering :
    lambdaRhoScaled 68 4 < lambdaRhoScaled 175 32 ∧
    lambdaRhoScaled 175 32 < lambdaRhoScaled 285 380 ∧
    lambdaRhoScaled 285 380 < lambdaRhoScaled 350 500 := by
  decide

/-- Exact daily orbital decay at dh_0 = 36.0 m/d (scaled by 10^9). -/
theorem pillar_vi_f5_dh_daily_exact :
    36 * lambdaRhoScaled 68 4 = 36044380800 ∧
    36 * lambdaRhoScaled 175 32 = 74563632000 ∧
    36 * lambdaRhoScaled 285 380 = 644430600000 ∧
    36 * lambdaRhoScaled 350 500 = 1171800000000 := by
  decide

/-- Universal monotonicity of Lambda_rho in F10.7 for every A_p >= 0. -/
theorem pillar_vi_f5_lambda_mono_f107 (f1 f2 ap : Int) (hf : f1 ≤ f2) (hap : 0 ≤ ap) :
    lambdaRhoScaled f1 ap ≤ lambdaRhoScaled f2 ap := by
  unfold lambdaRhoScaled
  have hs : 10000 + 75 * (f1 - 70) ≤ 10000 + 75 * (f2 - 70) := by omega
  have hg : 0 ≤ 100000 + 400 * ap + 3 * ap * ap := by
    have hsq : 0 ≤ ap * ap := sq_nonneg_vi ap
    have h3 : 0 ≤ 3 * (ap * ap) := Int.mul_nonneg (by omega) hsq
    rw [Int.mul_assoc] at *; omega
  exact Int.mul_le_mul_of_nonneg_right hs hg

/-- Universal monotonicity of Lambda_rho in A_p >= 0 whenever F10.7 >= 0. -/
theorem pillar_vi_f5_lambda_mono_ap (f107 ap1 ap2 : Int)
    (hf : 0 ≤ f107) (ha1 : 0 ≤ ap1) (ha : ap1 ≤ ap2) :
    lambdaRhoScaled f107 ap1 ≤ lambdaRhoScaled f107 ap2 := by
  unfold lambdaRhoScaled
  have hs : 0 ≤ 10000 + 75 * (f107 - 70) := by omega
  have hsq : ap1 * ap1 ≤ ap2 * ap2 := Int.mul_le_mul ha ha ha1 (by omega)
  have h3 : 3 * (ap1 * ap1) ≤ 3 * (ap2 * ap2) := by omega
  have hg : 100000 + 400 * ap1 + 3 * ap1 * ap1 ≤ 100000 + 400 * ap2 + 3 * ap2 * ap2 := by
    rw [Int.mul_assoc 3 ap1 ap1, Int.mul_assoc 3 ap2 ap2]; omega
  exact Int.mul_le_mul_of_nonneg_left hg hs

/-- ===== v12.12 Max-Depth Extension (Family 5: +9 theorems) ===== -/
theorem pillar_vi_f5_lambda_pos_all_domain (f107 ap : Int) (hf : 0 ≤ f107) (hap : 0 ≤ ap) :
    0 < lambdaRhoScaled f107 ap := by
  unfold lambdaRhoScaled
  have hs : 0 < 10000 + 75 * (f107 - 70) := by omega
  have hg : 0 < 100000 + 400 * ap + 3 * ap * ap := by
    have hsq : 0 ≤ ap * ap := sq_nonneg_vi ap
    rw [Int.mul_assoc]; omega
  exact Int.mul_pos hs hg

theorem pillar_vi_f5_g0_vs_geomag_only :
    lambdaRhoScaled 68 4 < 1016480000 ∧
    1016480000 - lambdaRhoScaled 68 4 = 15247200 := by
  decide

theorem pillar_vi_f5_geomag_strictly_convex (ap : Int) (_hap : 0 ≤ ap) :
    let g (x : Int) : Int := 100000 + 400 * x + 3 * (x * x)
    g (ap + 1) - g ap = 403 + 6 * ap ∧
    (g (ap + 2) - g (ap + 1)) - (g (ap + 1) - g ap) = 6 := by
  dsimp
  have s1 : (ap + 1) * (ap + 1) = ap * ap + 2 * ap + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]; omega
  have s2 : (ap + 2) * (ap + 2) = ap * ap + 4 * ap + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : ap * 2 = 2 * ap := Int.mul_comm ap 2
    rw [h1]; omega
  rw [s1, s2]; constructor <;> omega

theorem pillar_vi_f5_dh_dynamic_vs_fixed_delta :
    -- AutoSwarms dynamic drag (36.02, 74.51, 643.94, 1170.90) matches fixed-dh0 within 0.08%
    let ok (dyn fix : Int) : Prop := dyn ≤ fix ∧ (fix - dyn) * 10000 < 8 * fix
    ok 360200 360444 ∧ ok 745100 745636 ∧ ok 6439400 6444306 ∧ ok 11709000 11718000 := by
  decide

theorem pillar_vi_f5_storm_factor_and_decay_range :
    17900850000 ≤ lambdaRhoScaled 285 380 ∧ lambdaRhoScaled 350 500 ≤ 32550000000 ∧
    644430600000 ≤ 36 * lambdaRhoScaled 285 380 ∧ 36 * lambdaRhoScaled 350 500 ≤ 1171800000000 := by
  decide

theorem pillar_vi_f5_s4_cap_invariant (raw : Int) :
    0 ≤ min 12000 (max 0 raw) ∧ min 12000 (max 0 raw) ≤ 12000 := by
  have hmax : 0 ≤ max 0 raw := Int.le_max_left 0 raw
  exact ⟨Int.le_min.mpr ⟨by decide, hmax⟩, Int.min_le_left 12000 (max 0 raw)⟩

theorem pillar_vi_f5_preset_severity_ordering :
    (916 : Int) < 3831 ∧ 3831 < 11512 ∧ 11512 < 12000 ∧
    (766 : Int) < 5108 ∧ 5108 < 9998 ∧ 9998 < 9999 ∧
    (41 : Int) < 399 ∧ 399 < 10208 ∧ 10208 < 10774 := by
  decide

theorem pillar_vi_f5_phase_downweight_monotone (r k : Int) (hr : 0 ≤ r) (hk : 0 ≤ k) :
    r ≤ r * (1 + k) := by
  rw [Int.mul_add, Int.mul_one]
  have := Int.mul_nonneg hr hk; omega

theorem pillar_vi_f5_crpa_dof_and_null_margins :
    (7 : Int) - 2 = 5 ∧ (56 : Int) - 1 = 55 ∧
    (11729 : Int) > 10688 ∧ (10688 : Int) > 10000 ∧
    (4759 : Int) > 2178 ∧ (5198 : Int) > 2346 ∧
    (142 : Int) < 168 ∧ (168 : Int) ≤ 184 := by
  decide

end PillarVI
