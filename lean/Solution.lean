module
public import MultistateTowers

@[expose] public section


namespace Challenge

open MultistateTowers.DigitLiftK4
open MultistateTowers.MultiBandK6
open MultistateTowers.BregmanStability

theorem k4_and_k6_multiband_records :
    (∀ h0 s : Int, k4Cost (par h0) (par (h0 + s)) (par (h0 + 2 * s)) (par (h0 + 3 * s)) = 0) ∧
    checkAllK4Paths = true ∧
    (checkFiniteRadixK4 1 = true ∧ checkFiniteRadixK4 3 = true ∧ checkFiniteRadixK4 5 = true) ∧
    checkAll512K6Paths = true ∧
    countK6Feasible = (32, 8) ∧
    ((11 : Nat) * 5 > 3 * 18 ∧ (18 : Nat) ^ 200 < 2 ^ 143 * 11 ^ 200) := by
  exact ⟨k4_cost_vanishes_on_affine,
         k4_five_ninths_unique_bad_path,
         k4_finite_radix_s1_s3_s5,
         k6_four_band_eleven_eighteenths_certified,
         k6_feasible_counts,
         ⟨k6_beats_twoband_three_fifths.1, k6_beats_twoband_three_fifths.2.1⟩⟩

theorem bregman_stability_and_corners :
    (∀ (n : Nat) (refl : Nat → Nat → Nat) (_ : OddReflection n refl) (δ : Nat → Int),
      sumFin n δ = 0 →
      sumFin n (fun x => sumFin n (fun y =>
        δ x * δ y + δ x * δ (refl y x) + δ y * δ (refl y x))) = 0) ∧
    (∀ x y d : Nat, (x + 2 * y) + (x + 2 * (y + d)) = 2 * ((x + d) + 2 * y)) ∧
    ((580518347 : Nat) > 580514780) := by
  exact ⟨fun n refl href δ hz => odd_group_zero_hessian_on_tangent n refl href δ hz,
         corner_to_3ap_projection,
         corners_constant_improves_deldor14⟩

end Challenge
