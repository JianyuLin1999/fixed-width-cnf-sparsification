import HullGraph

/-!
# The optimal graph cover gives the reverse comparison
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}


theorem choose_cover (he : ∀ E ∈ H, E.Nonempty) (p : ℝ) :
    ∃ G, Covers G H ∧ ∀ T, Covers T H → price (fun _ => p) G ≤ price (fun _ => p) T := by
  let A := (span H).powerset.powerset.filter (fun T => Covers T H)
  have hh (T : Graph V) (ht : Covers T H) : T ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr fun F hf => ?_,ht⟩
    obtain ⟨E,he',hu⟩ := (ht.2 F hf).2
    exact mem_powerset.mpr fun v hv => mem_biUnion.mpr ⟨E,he',hu hv⟩
  obtain ⟨G,hg,h⟩ := exists_min_image A (price (fun _ => p)) ⟨H,hh H
    ⟨fun E hE => ⟨E,hE,Subset.rfl⟩, fun E hE => ⟨he E hE,E,hE,Subset.rfl⟩⟩⟩
  exact ⟨G,(mem_filter.mp hg).2,fun T ht => h T (hh T ht)⟩

theorem cap (hg : Covers G H)
    (hm : ∀ T, Covers T H → price (fun _ => p) G ≤ price (fun _ => p) T)
    (hp : 0 < p) (v : V) : price (fun _ => p) (links G v) ≤ p := by
  rcases (links G v).eq_empty_or_nonempty with h|⟨F,hf⟩
  · simp [h,price,hp.le]
  let A := G.filter fun F => v ∉ F
  have h₁ : Covers ({{v}} ∪ A) H := by
    constructor
    · intro E he
      obtain ⟨D,hd,hs⟩ := hg.1 E he
      by_cases hv : v ∈ D
      · exact ⟨{v},mem_union_left _ (mem_singleton_self _),singleton_subset_iff.mpr (hs hv)⟩
      exact ⟨D,mem_union_right _ (mem_filter.mpr ⟨hd,hv⟩),hs⟩
    intro E he
    rcases mem_union.mp he with h|h
    · obtain ⟨hw,hv⟩ := mem_filter.mp hf
      obtain ⟨D,hd,hs⟩ := (hg.2 F hw).2
      rw [mem_singleton.mp h]
      exact ⟨singleton_nonempty _, D,hd,singleton_subset_iff.mpr (hs hv)⟩
    exact hg.2 E (mem_filter.mp h).1
  have h₂ := (hm _ h₁).trans (subadd (fun _ => hp.le) _ _)
  have he : price (fun _ => p) (links G v) + price (fun _ => p) A = price (fun _ => p) G :=
    sum_filter_add_sum_filter_not G (fun F => v ∈ F) _
  rw [show price (fun _ => p) ({{v}} : Graph V) = p by simp [price]] at h₂
  linarith

theorem graph (he : ∀ E ∈ H, E.Nonempty) (hr : ∀ E ∈ H, E.card ≤ 2)
    (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ G, Covers G H ∧ (∀ T, Covers T H → price (fun _ => p) G ≤ price (fun _ => p) T) ∧
      Real.log (ordinary G p) ≤ Real.exp 2 * price (fun _ => p) G := by
  obtain ⟨G,hg,hm⟩ := choose_cover he p
  have hr' : ∀ E ∈ G, E.card ≤ 2 := by
    intro E hE
    obtain ⟨F,hf,h⟩ := (hg.2 E hE).2
    exact (card_le_card h).trans (hr F hf)
  refine ⟨G,hg,hm,graph_bound hr' hp.le (fun v => ?_)⟩
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul,mul_assoc,←sq]
  refine le_trans ?_ (cap hg hm hp v)
  rw [price,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun E hE => ?_
  rw [prod_const]
  exact pow_le_pow_of_le_one hp.le hp' (hr' E (mem_filter.mp hE).1)


end Growth
end
end Flagship.Containers.Fragments
