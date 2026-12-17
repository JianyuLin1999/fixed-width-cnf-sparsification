import StarBudget

/-!
# Covering by designated vertices and their mean number of appearances
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


/-- The cells may overlap. Dropping a redundant designation can only decrease the mean. -/
def Points (W : Finset V) (H : Graph V) (J : V → Graph V) : Prop :=
  (∀ E ∈ H, ∃ v ∈ W, E ∈ J v) ∧ (∀ v ∈ W, ∀ E ∈ J v, v ∈ E ∧ E ∈ H)

def seen (W : Finset V) (J : V → Graph V) (X : Finset V) :=
  W.filter (fun v => ¬ Legal (J v) X)

def charge (W : Finset V) (a : ℝ) (J : V → Graph V) : ℝ :=
  law W a (fun X => (seen W J X).card)

omit [DecidableEq V] in
theorem charge_eq (W : Finset V) (a : ℝ) (J : V → Graph V) :
    charge W a J = ∑ v ∈ W, hit W a (J v) := by
  have he (X : Finset V) : ((seen W J X).card : ℝ) = ∑ v ∈ W, fired (J v) X := by
    rw [seen,←sum_boole]
    refine sum_congr rfl fun v _ => ?_
    unfold fired okay
    by_cases h : Legal (J v) X <;> simp [h]
  simp only [charge,he,←fired_law,law,op,mul_sum]
  rw [sum_comm,sum_div]

theorem combine_graphs (hq : 0 ≤ q) (W : Finset V) (G : V → Graph V) :
    bill q (W.biUnion G) ≤ ∑ v ∈ W, bill q (G v) := by
  induction W using Finset.induction_on with
  | empty => simp [bill_none]
  | @insert v W hv ih =>
    rw [biUnion_insert,sum_insert hv]
    exact (subadd (fun _ => hq) _ _).trans (add_le_add le_rfl ih)

theorem combine_points {J G : V → Graph V} (hj : Points W H J)
    (hg : ∀ v ∈ W, Covers (G v) (J v)) : Covers (W.biUnion G) H := by
  constructor
  · intro E he
    obtain ⟨v,hv,hm⟩ := hj.1 E he
    obtain ⟨F,hf,hs⟩ := (hg v hv).1 E hm
    exact ⟨F,mem_biUnion.mpr ⟨v,hv,hf⟩,hs⟩
  · intro F hf
    obtain ⟨v,hv,hm⟩ := mem_biUnion.mp hf
    obtain ⟨hn,E,he,hs⟩ := (hg v hv).2 F hm
    exact ⟨hn,E,(hj.2 v hv E he).2,hs⟩

/-- Every preassigned choice of vertices supplies an integral cover. -/
theorem point_cover (hk : 0 < k) (hr : ranked H W r) (hk' : r ≤ 2^k)
    (hq : 0 ≤ q) (ha : 4096*k*q ≤ a) {J : V → Graph V} (hj : Points W H J) :
    ∃ G, Covers G H ∧ chance k * chance a * bill q G ≤ q * charge W a J := by
  have hc (v : V) (hv : v ∈ W) :=
    star_budget hk (H:=J v) (fun E he => hr E (hj.2 v hv E he).2)
      hk' hq ha hv (fun E he => (hj.2 v hv E he).1)
  choose! G hg hm using hc
  refine ⟨_, combine_points hj hg,?_⟩
  rw [charge_eq,mul_sum]
  have h0 : 0 ≤ a := le_trans (by positivity) ha
  refine (mul_le_mul_of_nonneg_left (combine_graphs hq W G)
    (mul_nonneg (chance_nn (Nat.cast_nonneg k)) (chance_nn h0))).trans ?_
  rw [mul_sum]
  exact sum_le_sum hm



end
end Flagship.Containers.Routing
