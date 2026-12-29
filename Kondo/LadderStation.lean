module

public import Kondo.LadderExtra

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable {ψ : M → M → ℝ} {l : ℝ}

variable {X : Type} [Fintype X] [AddCommGroup X] {π : M → X}

def via (π : M → X) (D : X → X → ℝ) (a b : M) := D (π a) (π b)

structure TicketMap (D : X → X → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ D i j
  row : ∀ i, ∑ j, D i j ≤ 1

omit [AddCommGroup X] in
theorem TicketMap.pull {D : X → X → ℝ} (h : TicketMap D) (π : M → X) :
    ChargeMap (via π D) :=
  ⟨fun i j => h.nn (π i) (π j),fun i j =>
    (single_le_sum (f:=D (π i)) (fun k _ => h.nn (π i) k) (mem_univ (π j))).trans (h.row _)⟩

def markedBill (π : M → X) (q : ℝ) (f : X → ℝ) (k : Link I M) :=
  ticket q k.1 * hits (fun x => f (π x)) k.1

theorem uniform_spread (hq : 0 < q) (hl : 0 < l) (hs : 2*l ≤ s)
    (Z : Wire I M) (π : M → X) (f : X → ℝ) (hf : ∑ y, f y ≤ 1)
    (hz : budgetF Z (fees (ticket (q*s))) ≤ a) :
    ∑ y, budgetF Z (markedBill π (q*l) (fun x => f (x+y))) ≤ l/s*a := by
  have hs' : 0 < s := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [← budgetF_mul]
  have he := extra_sum Z (fun y u => f (π u+y)) (q*l)
  refine he.trans_le ?_
  apply budgetF_mono
  intro k _
  have ht (u : M) : ∑ y, f (π u+y) ≤ 1 :=
    (Equiv.sum_comp (Equiv.addLeft (π u)) f).trans_le hf
  exact (mul_le_mul_of_nonneg_left (hits_le ht k.1) (by unfold ticket; positivity)).trans
    (discount hq hl hs _)

def Stationary (π : M → X) (Z : I → Wire I M) (u : X → I) :=
  ∀ (q : ℝ) (f : X → ℝ) (y : X),
    budgetF (Z (u y)) (markedBill π q f) =
    budgetF (Z (u 0)) (markedBill π q (fun x => f (x+y)))

theorem Stationary.damper {D : X → X → ℝ} {u : X → I} (ht : TicketMap D)
    (hq : 0 < q) (hl : 0 < l) (hs : 2*l ≤ s) (ha : 0 ≤ a)
    (h : Stationary π Z u) (hz : Mass Z (ticket (q*s)) a) (m : List M) :
    ∑ y, budgetF (Z (u y)) (extra (via π D) (q*l) m) ≤ l/s*a := by
  have hs' : 0 < s := by linarith
  unfold extra acrossCost
  cases m.reverse with
  | nil =>
    simp [budgetF]
    positivity
  | cons b m =>
    refine le_trans ?_ (uniform_spread hq hl hs (Z (u 0)) π (D (π b)) (ht.row _) (hz _))
    exact le_of_eq (sum_congr rfl fun y _ => h _ (D (π b)) y)

end Reduction

end Kondo
