module

public import Kondo.ElimLayer
public import Kondo.ElimTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Noise

variable {I M L : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b h k p q r s t u v w z : ℝ} {A B W : List I} {m : List M} {i x y : I}
variable {C U : I → I → ℝ} {J : I → Poly I M} {G : Input I M}
  {v₀ : Poly I M} {L₀ : Key I M}

variable [Fintype I] [Fintype M]

theorem Permit.control (h : Permit C U J d b r p q) (hs : Step C U J G)
    (hf : ∀ i j, f j ≤ f i + d i j)
    (h0 : ∀ u, |G u []| ≤ legCost q p f u) (u : Key I M) (A : List I) :
    |G u A| ≤ unitCost q p u * (1+reach f (u.2++A))*(b+r)^A.length := by
  obtain ⟨m,hm,hg⟩ := hs.rough h.hq h.hp h.hr
  let F (l : Key I M) (B : List I) := 1+reach f (l.2++B)
  have hv (l : Key I M) : Charge (F l) := by
    constructor
    · intro B
      simp only [F,List.append_nil]
      exact add_le_add_right (reach_le (reach_nn f _) fun j hj =>
        in_reach _ (List.mem_append.mpr (.inl hj))) _
    intro A B he
    exact congrArg (1 + ·) (reach_perm f (he.append_left _))
  have hx (l : Key I M) : 0 ≤ F l [] := add_nonneg zero_le_one (reach_nn _ _)
  have hc (l : Key I M) : |G l []| ≤ unitCost q p l * F l [] := by
    simpa only [F,List.append_nil,legCost] using h0 l
  suffices H : ∀ l, Meter C b r (fun B => unitCost q p l * F l B) (G l) from (H u).bound A
  apply h.free.cost h.flip hs.skew h.hn h.hr.le (fun l => (unitCost_pos h.hq h.hp l).le)
    hv hx (fun l => h.free.free (hs.skew l) (hg l)) hm hc
  intro t ht hi l i
  rw [hs.root]
  apply ((h.tail ht hf hi l i).add (h.layer ht hf hi l i)).mono h.hn h.hr.le
  intro B
  change r/4 * (unitCost q p l * (t + F l (i::B))) + r/4 * _ ≤ _
  unfold density
  have ha := (hv l).init (i::B)
  have hn := mul_nonneg (mul_nonneg h.hr.le (unitCost_pos h.hq h.hp l).le) ((hx l).trans ha)
  unfold F at hn ⊢
  linarith only [hn]

def sample (G : Input I M) (k : Key I M) := G (k.1,[]) k.2
def boundary (G : Input I M) (k : Key I M) := G k []

theorem Permit.test (h : Permit C U J d b r p q) (hs : Step C U J G)
    (hf : ∀ i j, f j ≤ f i + d i j)
    (h0 : ∀ u, |boundary G u| ≤ legCost q p f u) (u : Key I M) :
    |sample G u| ≤ legCost q (b+r) f u := by
  apply le_trans (h.control hs hf h0 (u.1,[]) u.2)
  simp only [legCost,unitCost,List.length_nil,pow_zero,List.nil_append,mul_one]
  exact le_of_eq (by ring)

end Reduction

end Kondo
