/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`Solution.lean`) — MultistateTowers.
Discharges all 5 headline targets from `Challenge.lean` with byte-exact signatures,
zero `sorry`, zero `admit`, zero `native_decide`, zero `Classical.choice` (`[propext, Quot.sound]`).
-/
module

public import MultistateTowers

@[expose] public section

namespace MultistateTowers.Palomar

def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFin k f + f k

structure OddReflection (n : Nat) (refl : Nat → Nat → Nat) : Prop where
  sum_row : ∀ (δ : Nat → Int) (y : Nat), y < n → sumFin n (fun x => δ (refl y x)) = sumFin n δ
  sum_col : ∀ (δ : Nat → Int) (x : Nat), x < n → sumFin n (fun y => δ (refl y x)) = sumFin n δ

def k4Cost (p0 p1 p2 p3 : Int) : Int := p0 - p1 - p2 + p3

def par (x : Int) : Int := x % 2

private theorem sumFin_eq : ∀ n f, sumFin n f = MultistateTowers.BregmanStability.sumFin n f
  | 0, _ => rfl
  | k + 1, f => by
    simp only [sumFin, MultistateTowers.BregmanStability.sumFin, sumFin_eq k f]

private theorem toCoreRefl {n : Nat} {refl : Nat → Nat → Nat} (h : OddReflection n refl) :
    MultistateTowers.BregmanStability.OddReflection n refl where
  sum_row δ y hy := by
    rw [← sumFin_eq, ← sumFin_eq]; exact h.sum_row δ y hy
  sum_col δ x hx := by
    rw [← sumFin_eq, ← sumFin_eq]; exact h.sum_col δ x hx

theorem target_odd_group_bregman_zero_hessian (n : Nat) (refl : Nat → Nat → Nat)
    (hrefl : OddReflection n refl) (δ : Nat → Int) (hsum : sumFin n δ = 0) :
    sumFin n (fun x => sumFin n (fun y =>
      δ x * δ y + δ x * δ (refl y x) + δ y * δ (refl y x))) = 0 := by
  have h1 : ∀ x, sumFin n (fun y => δ x * δ y + δ x * δ (refl y x) + δ y * δ (refl y x)) =
      MultistateTowers.BregmanStability.sumFin n (fun y => δ x * δ y + δ x * δ (refl y x) + δ y * δ (refl y x)) :=
    fun x => sumFin_eq n _
  rw [sumFin_eq]
  have hf : (fun x => sumFin n (fun y => δ x * δ y + δ x * δ (refl y x) + δ y * δ (refl y x))) =
      (fun x => MultistateTowers.BregmanStability.sumFin n (fun y => δ x * δ y + δ x * δ (refl y x) + δ y * δ (refl y x))) :=
    funext h1
  rw [hf]
  exact MultistateTowers.BregmanStability.odd_group_zero_hessian_on_tangent n refl (toCoreRefl hrefl) δ
    (by rw [← sumFin_eq]; exact hsum)

theorem target_k4_affine_cost_vanishes (h0 s : Int) :
    k4Cost (par h0) (par (h0 + s)) (par (h0 + 2 * s)) (par (h0 + 3 * s)) = 0 :=
  MultistateTowers.DigitLiftK4.k4_cost_vanishes_on_affine h0 s

theorem target_k4_quadratic_energy (u d : Int) :
    u * u - (u + d) * (u + d) - (u + 2 * d) * (u + 2 * d) + (u + 3 * d) * (u + 3 * d) =
    4 * (d * d) :=
  MultistateTowers.DigitLiftK4.k4_quadratic_energy_identity u d

theorem target_corners_to_3ap_projection (x y d : Nat) :
    (x + 2 * y) + (x + 2 * (y + d)) = 2 * ((x + d) + 2 * y) :=
  MultistateTowers.BregmanStability.corner_to_3ap_projection x y d

theorem target_k6_four_band_beats_three_fifths :
    (11 : Nat) * 5 > 3 * 18 ∧ (18 : Nat) ^ 200 < 2 ^ 143 * 11 ^ 200 :=
  ⟨MultistateTowers.MultiBandK6.k6_beats_twoband_three_fifths.1,
   MultistateTowers.MultiBandK6.k6_beats_twoband_three_fifths.2.1⟩

end MultistateTowers.Palomar
