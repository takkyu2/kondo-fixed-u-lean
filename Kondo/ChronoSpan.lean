module

public import Kondo.GapsWeighted

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas

variable {V X : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B D S Y : Op V} {T g u dt : ℝ} {η : V → ℝ}
  {π : X → V} {τ : X → ℝ} {F : X → X → ℝ} {i : X}
  {W U : List (Gas.Field X)} {Z : List X} {f : Obs X}

def Span (A : Op V) :=
  ∀ P : Op V → Prop, (∀ b, P (Gas.packet b)) →
    (∀ X Y, P X → P Y → P (X+Y)) → (∀ (a : ℝ) X, P X → P (a • X)) → P A

structure Only (A : Op V) : Prop where
  acts : ∀ B, Span B → Span (A*B)
  slide : ∀ Y, neutral Y → Commute A Y

theorem Only.one : Only (1:Op V) :=
  ⟨fun _ h => by rwa [one_mul],fun _ _ => Commute.one_left _⟩
theorem Only.basis (i : V) (m : Mark) : Only (atSite i (pauli (spinTag m))) := by
  refine ⟨?_,fun _ h => h i _⟩
  intro B h P hp ha hs
  apply h (fun Y => P (atSite i (pauli (spinTag m)) * Y))
  · intro b
    simpa [packet_attach] using hp (Gas.attach id i m b)
  · intro X Y hx hy; rw [mul_add]; exact ha _ _ hx hy
  intro a X hx; rw [mul_smul_comm]; exact hs _ _ hx

theorem Only.mul (ha : Only A) (hb : Only B) : Only (A*B) :=
  ⟨fun X h => by rw [mul_assoc]; exact ha.acts _ (hb.acts _ h),
    fun _ h => (ha.slide _ h).mul_left (hb.slide _ h)⟩

theorem Only.add (ha : Only A) (hb : Only B) : Only (A+B) := by
  refine ⟨?_,fun _ h => (ha.slide _ h).add_left (hb.slide _ h)⟩
  intro Y hy P hp hadd hs
  rw [add_mul]
  exact hadd _ _ (ha.acts _ hy _ hp hadd hs) (hb.acts _ hy _ hp hadd hs)

theorem Only.scale (ha : Only A) (a : ℝ) : Only (a • A) := by
  refine ⟨?_,fun _ h => (ha.slide _ h).smul_left _⟩
  intro Y hy P hp hadd hs
  rw [smul_mul_assoc]
  exact hs _ _ (ha.acts _ hy _ hp hadd hs)

theorem Only.sub (ha : Only A) (hb : Only B) : Only (A-B) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ B]
  exact ha.add (hb.scale _)

theorem Only.sum {d : X → Op V} (s : Finset X) (h : ∀ i ∈ s, Only (d i)) :
    Only (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Only.one (V:=V)).scale 0
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun x hx => h x (mem_insert_of_mem hx))

theorem Only.span (ha : Only A) : Span A := by
  have h : Span (1:Op V) := fun P hp _ _ => by simpa using hp (emptyPacket V)
  simpa using ha.acts _ h

end Chrono

end Reduction

end Kondo
