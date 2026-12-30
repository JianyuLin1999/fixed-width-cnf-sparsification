import SplitPool
import SpectrumPure

/-!
# An explicit matching attaining the bound

There are two choices of endpoint per edge. Every family of more than half
of all choices contains a complementary pair. This argument does not use
the upper bound on the number of optima.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split.Matching
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {k : ℕ}

def pairAt (i : Fin k) : Finset (Fin k × Bool) := univ.image (fun b => (i,b))

def edges (k : ℕ) : Graph (Fin k × Bool) := univ.image pairAt

def chooseSet (f : Fin k → Bool) := univ.image (fun i => (i,f i))

theorem pair_mem {i : Fin k} {v : Fin k × Bool} :
    v ∈ pairAt i ↔ i = v.1 := by
  obtain ⟨j,b⟩ := v
  cases b <;> simp [pairAt,eq_comm]

theorem small : ranked (edges k) univ 2 := by
  intro E he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact ⟨⟨(i,false),pair_mem.mpr rfl⟩,subset_univ _,card_image_le.trans (by simp)⟩

theorem budget : Costly (edges k) (fun _ => 1) k := by
  intro G hg
  have h (i : Fin k) := hg.1 (pairAt i) (mem_image_of_mem _ (mem_univ _))
  choose F hF hsub using h
  have hi : Injective F := by
    intro i j he
    obtain ⟨v,hv⟩ := hg.2 (F i) (hF i)
    exact (pair_mem.mp (hsub i hv)).trans
      (pair_mem.mp (hsub j (he ▸ hv))).symm
  have hc : (univ.image F).card ≤ G.card :=
    card_le_card (image_subset_iff.mpr fun i _ => hF i)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hc
  simpa [Fragments.price] using (Nat.cast_le.mpr hc : (k:ℝ) ≤ G.card)

theorem picked {f : Fin k → Bool} {v : Fin k × Bool} :
    v ∈ chooseSet f ↔ f v.1 = v.2 := by
  obtain ⟨i,b⟩ := v
  simp [chooseSet]

theorem distinct : Injective (chooseSet (k:=k)) := by
  intro f g he
  funext i
  have hp : (i,g i) ∈ chooseSet g := picked.mpr rfl
  rw [← he] at hp
  exact picked.mp hp

theorem optimal (f : Fin k → Bool) :
    Pure (edges k) univ (fun _ => 1) k (chooseSet f) := by
  refine ⟨subset_univ _,?_,touches.mpr ?_⟩
  · have hi : Injective (fun i => (i,f i)) := fun _ _ he => (Prod.mk.inj he).1
    simp [chooseSet,card_image_of_injective _ hi]
  intro E he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact ⟨(i,f i),pair_mem.mpr rfl,picked.mpr rfl⟩

theorem all_pure {B : Finset (Fin k × Bool)} :
    Pure (edges k) univ (fun _ => 1) k B ↔ ∃ f, B = chooseSet f := by
  constructor
  · intro h
    have hh (i : Fin k) : ∃ b, (i,b) ∈ B := by
      obtain ⟨v,hv,hB⟩ := touches.mp h.2.2 (pairAt i) (mem_image_of_mem _ (mem_univ _))
      exact ⟨v.2,by rw [pair_mem.mp hv];exact hB⟩
    choose f hf using hh
    have h₀ : (chooseSet f).card = k := by simpa using (optimal f).2.1
    have h₁ : B.card = k := by simpa using h.2.1
    exact ⟨f,(eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hf i)
      (h₁.trans h₀.symm).le).symm⟩
  rintro ⟨f,rfl⟩
  exact optimal f

theorem size : (univ.image (chooseSet (k:=k))).card = 2^k := by
  simp [card_image_of_injective _ distinct]

/-- At half weights the same covers minimize the vertex sum, but buying edges costs less. -/
theorem half_weights (k : ℕ) :
    let w := fun _ : Fin k × Bool => (1/2 : ℝ)
    (∀ B, Hits (singles B) (edges k) → k/2 ≤ ∑ v ∈ B, w v) ∧
    (∀ f, Pure (edges k) univ w (k/2) (chooseSet f)) ∧
    Costly (edges k) w (k/4) ∧ Hits (edges k) (edges k) ∧
    Fragments.price w (edges k) = k/4 := by
  intro w
  have lower_card (G : Graph (Fin k × Bool)) (hg : Hits G (edges k)) :
      (k:ℝ) ≤ G.card := by simpa [Fragments.price] using budget G hg
  have hw : ∀ v, 0 < w v := fun _ => by norm_num [w]
  have he (i : Fin k) : (pairAt i).card = 2 := by
    simp [pairAt]
  refine ⟨?_,?_,lower hw ?_,⟨fun E h => ⟨E,h,Subset.rfl⟩,fun E h => (small E h).1⟩,?_⟩
  · intro B hb
    have h := budget _ hb
    rw [sites_price] at h
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    simp only [w,sum_const,nsmul_eq_mul]
    linarith
  · intro f
    have h := optimal (k:=k) f
    refine ⟨h.1,?_,h.2.2⟩
    have hn : (chooseSet f).card = k := by simpa using h.2.1
    simp [w,hn,div_eq_mul_inv]
  · intro G hg
    have h := lower_card G (to_hits hg)
    calc
      (k:ℝ)/4 ≤ ∑ _E ∈ G, (1/4:ℝ) := by
        rw [sum_const,nsmul_eq_mul]
        linarith
      _ ≤ Fragments.price w G := by
        apply sum_le_sum
        intro E he'
        obtain ⟨_,A,ha,hs⟩ := hg.2 E he'
        have hn := (card_le_card hs).trans (small A ha).2.2
        rw [show w = fun _ => (1/2:ℝ) from rfl,prod_const]
        exact (by norm_num : (1/4:ℝ) ≤ (1/2)^2).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  · have hi : Injective (pairAt (k:=k)) := by
      intro i j h
      have hm : (j,false) ∈ pairAt i := h.symm ▸ pair_mem.mpr rfl
      exact pair_mem.mp hm
    unfold Fragments.price edges
    rw [sum_image hi.injOn]
    simp [w,prod_const,he]
    ring

def flipAll (f : Fin k → Bool) : Fin k → Bool := fun i => !(f i)

/-- A strict majority contains opposite choices on every coordinate at once. -/
theorem no_common (J : Finset (Fin k → Bool)) (hn : 2^k < 2 * J.card) :
    core univ chooseSet J = ∅ := by
  have hinj : Injective (flipAll (k:=k)) :=
    (show Involutive (flipAll (k:=k)) by intro f;funext i;simp [flipAll]).injective
  have h : ¬Disjoint J (J.image flipAll) := by
    intro hd
    have hx := card_le_univ (J ∪ J.image flipAll)
    rw [card_union_of_disjoint hd,card_image_of_injective _ hinj] at hx
    simp at hx
    omega
  obtain ⟨g,hg,hg'⟩ := not_disjoint_iff.mp h
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hg'
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have a := (mem_core.mp hv).2
  have he := (picked.mp (a f hf)).trans (picked.mp (a _ hg)).symm
  simp [flipAll] at he

/-- Sharpness for every subfamily of size at least thirty-three on six edges. -/
theorem equality (J : Finset (Fin 6 → Bool)) (hn : 33 ≤ J.card) :
    left univ (fun _ => 1) chooseSet 6 J = 6 := by
  simp [left,mass,no_common J (by omega)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split.Matching
