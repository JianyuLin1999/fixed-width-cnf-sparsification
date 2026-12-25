import SpectrumSeparate

/-!
# A bounded packing gives one list covering every good prefix
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def Separated (H : Graph V) (W : Finset V) (w : V → ℝ) (T δ : ℝ)
    (A : Graph V) : Prop :=
  (∀ B ∈ A, ∃ X, Seed H W w T δ X B) ∧
  ∀ B ∈ A, ∀ D ∈ A, B ≠ D → (1:ℝ)/2 - 2*δ ≤ ∑ v ∈ B \ D, w v

theorem as_pack (hδ : δ ≤ 1/8) (ha : Separated H W w T δ A) (hn : n ≤ A.card) :
    Pack H W w T δ n := by
  let e := A.equivFin.symm
  let f (i : Fin n) := (e (Fin.castLE hn i)).val
  have hm (i) : f i ∈ A := (e (Fin.castLE hn i)).property
  refine ⟨f,fun i => ?_,fun i j hij => le_trans
    (show (1:ℝ)/4 ≤ 1/2 - 2*δ by linarith) (ha.2 _ (hm i) _ (hm j) ?_)⟩
  · obtain ⟨X,hx⟩ := ha.1 (f i) (hm i)
    exact hx.1
  intro he
  exact hij (Fin.ext (congrArg (@Fin.val A.card) (e.injective (Subtype.ext he))))

theorem cores (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hc : Costly H w T) (hδ : δ ≤ 1/8) (hn : ¬ Pack H W w T δ (n+1)) :
    ∃ A : Graph V, A.card ≤ n ∧ Separated H W w T δ A ∧ (∀ B ∈ A, Near H W w T δ B) ∧
      ∀ X, Good H w T δ X → ∃ B ∈ A, Disjoint B X := by
  let L := W.powerset.powerset.filter (Separated H W w T δ)
  have zero : ∅ ∈ L := by simp [L,Separated]
  have hm (A : Graph V) (ha : Separated H W w T δ A) : A ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,ha⟩
    intro B hb
    obtain ⟨X,hx⟩ := ha.1 B hb
    exact mem_powerset.mpr hx.1.1
  obtain ⟨A,ha,hmax⟩ := exists_max_image L Finset.card ⟨_,zero⟩
  have hh := (mem_filter.mp ha).2
  refine ⟨A,le_of_not_gt (fun h => hn (as_pack hδ hh h)),hh,?_,?_⟩
  · intro B hb
    obtain ⟨X,hx⟩ := hh.1 B hb
    exact hx.1
  intro X hx
  by_contra! h
  obtain ⟨B,hb⟩ := seed hw hr hc hx
  have hg (D) (hd : D ∈ A) := seed_gap (hh.1 D hd).choose_spec hb (h D hd)
  have hB : B ∉ A := by
    intro h₁
    have hh' := (hg B h₁).1
    simp at hh'
    linarith
  have hj : Separated H W w T δ (insert B A) := by
    constructor
    · intro D hd
      rcases mem_insert.mp hd with rfl|h₁
      · exact ⟨X,hb⟩
      exact hh.1 D h₁
    intro D hd E he hne
    rcases mem_insert.mp hd with rfl|h₁ <;> rcases mem_insert.mp he with rfl|h₂
    · exact (hne rfl).elim
    · exact (hg _ h₂).2
    · exact (hg _ h₁).1
    exact hh.2 _ h₁ _ h₂ hne
  have hg' := hmax _ (hm _ hj)
  rw [card_insert_of_notMem hB] at hg'
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum
