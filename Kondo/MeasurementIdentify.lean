module

public import Kondo.MeasurementEdge

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Info Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d : ℝ} {θ : ℕ → ℝ}

def frequent (g u : ℝ) (θ : ℕ → ℝ) (c : ℕ → Bool) (a : ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ᶠ m in atTop,
    Real.exp (-r*(Fintype.card (Cube m):ℝ)) ≤ tail g u (θ m) a (c m) m

theorem necessary (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) (c : ℕ → Bool)
    (ha : frequent g u θ c a) : a ≤ cubeMagnetization g u T := by
  by_contra! hx
  obtain ⟨r,hr,he⟩ := suppressed hg hu ht hl c hx
  obtain ⟨m,hl,hu⟩ := ((ha (r/2) (by positivity)).and he).exists
  have h := Real.exp_le_exp.mp (hl.trans hu)
  exact h.not_gt (mul_lt_mul_of_pos_right (by linarith only [hr]) (Cubic.volume m))

theorem sharp (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) (c : ℕ → Bool) :
    IsLUB {a : ℝ | a = 0 ∨ (0 < a ∧ frequent g u θ c a)} (cubeMagnetization g u T) := by
  have hn := (Tiling.interval hg hu ht).1
  constructor
  · rintro a (rfl|⟨_,h⟩)
    · exact hn
    exact necessary hg hu ht hl c h
  intro b hb
  have hb0 : 0 ≤ b := hb (show (0:ℝ) = 0 ∨ _ from Or.inl rfl)
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  have ha0 := hb0.trans_lt ha
  exact ha.not_ge (hb (Or.inr ⟨ha0,fun _ => present hg hu ht hl c ha0.le ha'⟩))

theorem positive (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) (c : ℕ → Bool) :
    0 < cubeMagnetization g u T ↔ ∃ a : ℝ, 0 < a ∧ frequent g u θ c a := by
  constructor
  · intro hx
    obtain ⟨a,ha,ha'⟩ := exists_between hx
    exact ⟨a,ha,fun _ => present hg hu ht hl c ha.le ha'⟩
  rintro ⟨a,ha,hx⟩
  exact ha.trans_le (necessary hg hu ht hl c hx)

end Measurement

end Kondo
