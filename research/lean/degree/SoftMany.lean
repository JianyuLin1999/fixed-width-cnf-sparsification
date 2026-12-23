import SoftSlow

/-!
# Summing contributions from arbitrary overlapping subfamilies
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}
variable {J : Type} {I : Finset J} {o : J → Offer V}

def paid (I : Finset J) (o : J → Offer V) (E : Finset V) := ∑ j ∈ I, (o j).value E

def budget (I : Finset J) (o : J → Offer V) := ∑ j ∈ I, (o j).cost

theorem budget_mono (hv : ∀ j ∈ I, (o j).valid H W q) {K : Finset J} (h : K ⊆ I) :
    budget K o ≤ budget I o :=
  sum_le_sum_of_subset_of_nonneg h (fun _ hj _ => (hv _ hj).2.1)

theorem slow_miss (hv : ∀ j ∈ I, (o j).valid H W q) (hb : Based H W)
    (ht : Twin H) (hq : 0 < q) (hn : 0 < n) (hs : ∀ j ∈ I, (o j).rate ≤ 1)
    (hd : budget I o + 2 < n) (ha : Witness A q (cap n) n) :
    ∃ E ∈ A, paid I o E < 1-1/(n:ℝ) := by
  obtain ⟨_,_,μ,hr⟩ := ha
  have hh : n * μ.eval (∑ j ∈ I, (o j).value) ≤ (1+1/(n:ℝ))*budget I o := by
    rw [map_sum,mul_sum,budget,mul_sum]
    exact sum_le_sum fun j hj => Offer.slow (hv j hj) hb ht hq (hs j hj) hn hr
  by_contra! h
  have h₁ : μ.eval ((1-1/(n:ℝ)) • (fun _ => (1:ℝ))) ≤ μ.eval (∑ j ∈ I, (o j).value) := by
    refine μ.mono ?_
    intro E he
    simpa only [paid,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_one] using h E he
  rw [map_smul,smul_eq_mul,μ.one] at h₁
  have hx : (0:ℝ) < n := by positivity
  have hy := (mul_le_mul_of_nonneg_left h₁ hx.le).trans hh
  have hz : (n:ℝ)*(1-1/(n:ℝ))*1 = n-1 := by field_simp
  have hw : (1+1/(n:ℝ))*budget I o < budget I o+1 := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div,add_lt_add_iff_left,div_lt_one hx]
    linarith
  linarith

theorem entry_sum {j : J} (h : Offer.valid (V:=V) (o j) H W q) :
    ∑ E ∈ H, q^E.card*(o j).value E = (o j).weight * bill q (o j).part := by
  have hs := h.1
  have hh : ∀ E ∈ H, E ∉ (o j).part → q^E.card*(o j).value E = 0 :=
    fun E _ he => by simp [Offer.value,flag,he]
  rw [←sum_subset hs hh,bill_sum,mul_sum]
  exact sum_congr rfl fun E he => by simp [Offer.value,flag,he,mul_comm]

end
end Flagship.Containers.Routing.Soft.Families
