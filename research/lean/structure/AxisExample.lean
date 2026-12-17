import AxisFailure

/-!
# An explicit family meeting the density hypothesis at every even rank from four
-/
namespace Flagship.Containers.Routing.Cross.Axis
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {a b c : B} {i j : I} {q u : ℝ} {k r m n : ℕ}
variable {x y z w : Board I B} {S E F G : Finset (Board I B)} {A : Graph (Board I B)}


def dimension (m r : ℕ) := m^(r-1)/2

theorem dimensions (hm : Even m) (hm' : 2 ≤ m) (hr : 2 ≤ r) :
    0 < dimension m r ∧
    (2*Fintype.card (Fin (dimension m r)) : ℝ)*(1/(m:ℝ))^r = 1/m := by
  have h : 2*dimension m r = m^(r-1) :=
    Nat.two_mul_div_two_of_even (hm.pow_of_ne_zero (by omega))
  have hm₀ : 0 < m := by omega
  have hv := Nat.one_le_pow (r-1) m hm₀
  refine ⟨by omega,?_⟩
  have he : (2*Fintype.card (Fin (dimension m r)) : ℝ) = (m:ℝ)^(r-1) := by
    rw [Fintype.card_fin]; exact_mod_cast h
  rw [he,one_div,inv_pow,←div_eq_mul_inv,←one_div,div_eq_div_iff (by positivity) (by positivity)]
  rw [←pow_succ,Nat.sub_add_cancel (by omega),one_mul]

theorem example_core (hk : 3 ≤ Fintype.card B) (hr : 2*(Fintype.card B-1) = r)
    (hq : 0 < q) (hq' : q ≤ 1/2) (hi : (2*Fintype.card I : ℝ)*q^r = q)
    (x : Board I B) (i : I) (a : B) :
    let H := family I B
    let W := (univ : Finset (Board I B))
    Sparse H 1 ∧ ¬ Exposed H ∧ (∀ E ∈ H, E.card = r) ∧
    Covers H H ∧ (r:ℝ)*bill q H = q*W.card ∧ Heavy q (bill q H) H ∧
    (∀ A ⊆ H, ChainOnEdges A →
      Covers A A ∧ (Fintype.card B : ℝ) * bill q A ≤ 2*bill q H) := by
  have hb : ∀ E ∈ family I B, E.Nonempty := by
    intro E he
    rw [←card_pos,uniform he]
    omega
  exact ⟨sparse I B,failure hk x i a,fun _ he => (uniform he).trans hr,own_cover hb,
    exact_price hk hr hi,optimal hk hr hq hq' hi,fun A hs h =>
    ⟨own_cover (fun E he => hb E (hs he)),subprice hk hq hs h⟩⟩

abbrev Ground (m k : ℕ) := Board (Fin (dimension m (2*k))) (Fin (k+1))
def exampleFamily (m k : ℕ) : Graph (Ground m k) :=
  family (Fin (dimension m (2*k))) (Fin (k+1))

theorem separation (hk : 2 ≤ k) (hm : Even m) (hm' : 2 ≤ m) :
    let H := exampleFamily m k
    let W := (univ : Finset (Ground m k))
    let q := 1/(m:ℝ)
    Sparse H 1 ∧ ¬ Exposed H ∧ (∀ E ∈ H, E.card = 2*k) ∧
    Covers H H ∧ (2*(k:ℝ))*bill q H = q*W.card ∧ Heavy q (bill q H) H ∧
    (∀ A ⊆ H, ChainOnEdges A →
      Covers A A ∧ ((k:ℝ)+1)*bill q A ≤ 2*bill q H) := by
  obtain ⟨hd,hi⟩ := dimensions hm hm' (show 2 ≤ 2*k by omega)
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm'
  let i : Fin (dimension m (2*k)) := ⟨0,hd⟩
  let a : Fin (k+1) := ⟨0,by omega⟩
  let b : Fin (k+1) := ⟨1,by omega⟩
  let x : Ground m k := fun _ => symbol (show a ≠ b from fun e =>
    (show (0:ℕ) ≠ 1 by decide) (congrArg Fin.val e))
  have he := example_core (by rw [Fintype.card_fin]; omega : 3 ≤ Fintype.card (Fin (k+1)))
    (by rw [Fintype.card_fin]; omega : 2*(Fintype.card (Fin (k+1))-1) = 2*k)
    (one_div_pos.mpr (by linarith : (0:ℝ) < m)) (one_div_le_one_div_of_le (by norm_num) hmR) hi x i a
  simpa only [exampleFamily,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using he

end
end Flagship.Containers.Routing.Cross.Axis
