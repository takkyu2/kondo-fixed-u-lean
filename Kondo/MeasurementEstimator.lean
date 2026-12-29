module

public import Kondo.MeasurementBox
public import Kondo.QuayLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d : ℝ} {θ : ℕ → ℝ}

open Reduction.SectorField

def read (g u T h : ℝ) (c : Bool) (m : ℕ) :=
  T*Real.log (moment g u T (h/(2*T)) c m) / (Fintype.card (Cube m):ℝ) / h

theorem estimate (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hh : 0 < h) (hl : h ≤ 2*T) (c : Bool) (m : ℕ) :
    let x := slope g u T h c m
    read g u T h c m ∈ Set.Icc x (x + g*h/(4*T^2)) := by
  intro x
  have hn := Cubic.volume m
  have hs : h/(2*T) ≤ 1 := (div_le_one (by positivity)).mpr hl
  obtain ⟨h1,h2⟩ := bounds hg hu ht (by positivity) hs c m
  have h0 := lt_of_lt_of_le (Real.exp_pos _) h1
  have ha := Real.log_le_log (Real.exp_pos _) h1
  have hb := Real.log_le_log h0 h2
  rw [Real.log_exp,gap,mul_div_cancel₀ _ (show 2*T ≠ 0 by positivity)] at ha hb
  have hxx : x = (freeBox g u T 0 c m - freeBox g u T h c m)/h := rfl
  rw [hxx,read]
  constructor
  · rw [div_le_div_iff_of_pos_right hh,le_div_iff₀ hn]
    rw [div_le_iff₀ ht] at ha
    linarith only [ha]
  have he : (freeBox g u T 0 c m - freeBox g u T h c m)/h + g*h/(4*T^2) =
      (freeBox g u T 0 c m - freeBox g u T h c m + g*(h/(2*T))^2)/h := by
    field_simp
    ring
  rw [he,div_le_div_iff_of_pos_right hh,div_le_iff₀ hn]
  rw [le_div_iff₀ ht] at hb
  linarith only [hb]

end Measurement

end Kondo
