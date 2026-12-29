module

public import Kondo.TieLayer

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub

namespace Tied

variable {I X : Type} {C D : I → I → ℝ} {x y u v : I} {R : List I}
  {A B : Gas.Field X → Gas.Field X → ℝ} {Z : List X} {i : X} {b c : Bool}
  {W Y : List (Gas.Field X)} {f : Obs X} {φ : X → ℝ} {dt g h r a : ℝ}

variable {V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {E : Levels (oneBody J)}
  {F : X → X → ℝ} {U : V → Mono}

/-- Add the contact term only at the remaining interaction slots. -/
def markedCov (F : X → X → ℝ) (Z : List X) := Z.foldr both (Gas.kernel F)

omit [Fintype V] in
theorem marked_flip (F : X → X → ℝ) (Z : List X) :
    ∀ x y, markedCov F Z y x = -markedCov F Z x y := by
  induction Z with
  | nil => exact pairing_skew _
  | cons i Z ih => exact both_flip ih i

def records (π : X → V) (Z : List X) (dt g r : ℝ) (φ : X → ℝ) (F : X → X → ℝ)
    (U : V → Mono) := expand id Z dt g r φ (markedCov F Z) (Gas.history π Z U)

omit [Fintype V] in
theorem before_off (hw : Ordered π τ (i::Z) W) : Off i W := by
  intro w h hwi
  have he := hw.before w h i List.mem_cons_self
  rw [hwi] at he
  simp [earlier] at he

theorem records_cons (hi : i ∉ Z) (hw : Off i W) :
    let R := records π Z dt g r φ F
    records π (i::Z) dt g r φ F U W =
      localForm (dt*r) i (R U) W + (φ i * localForm (dt*r) i (R (Gas.attach π i none U)) W +
        ∑ a, exchangeAmp X g dt i a * ∑ b, sg (axis a) b *
          R (Gas.attach π i (some a) U) (legPair i a b ++ W)) := by
  intro R
  have hc := marked_flip F Z
  let H := expand id Z dt g r φ (both i (markedCov F Z))
  have he : H (Gas.history π (i::Z) U) = H (Gas.history π Z U) := by
    simp only [H,expand,LinearMap.comp_apply,build_history _ _ _ _ hi]
  have ha (m : Mark) : H (addAt i m (Gas.history π (i::Z) U)) =
      H (Gas.history π Z (Gas.attach π i m U)) := by
    simp only [H,expand,LinearMap.comp_apply,build_added _ _ _ _ hi]
  rw [records,show markedCov F (i::Z) = both i (markedCov F Z) by rfl,expand_eval (both_flip hc i)]
  unfold H at he ha
  simp only [he,ha,local_form hc hi hw,local_cross hc hi hw]
  rfl

end Tied

end Reduction

end Kondo
