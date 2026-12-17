import GateCost

/-!
# Dominating total rejections by the loss on conditioning
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {L : ℕ → Finset V} {D : Finset ℕ} {σ : Finset ℕ → Prop} {o : ℕ → ℕ}
  {Q : ℕ → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {w : ℕ → ℝ} {J : ℕ → Finset V → Finset V} {F : Finset V → Finset V}

omit [DecidableEq V] in
theorem rejected_saving (ha : 0 ≤ a) (h : ExchangeOn σ D) (ho : RanksBy D w o)
    (hw : ∀ i ∈ D, 0 ≤ w i) (hf : Injective o)
    (hp : ∀ i ∈ D, ∀ {X Y}, X ⊆ Y → Q i Y → Q i X) (W : Finset V) :
    accept W a (circuitGate D σ Q) *
        law W a (fun X => ∑ i ∈ rejected σ o (flags D Q X), w i) ≤
      saving W a (circuitGate D σ Q) (fun X => ∑ i ∈ flags D Q X, w i) := by
  let retain := fun X => ∑ i ∈ kept σ o (flags D Q X), w i
  let total := fun X => ∑ i ∈ flags D Q X, w i
  have hu : Monotone retain := fun _ Y hs =>
    max_rises h hf ho hw (flag_subset _ _ Y) (flag_up hp hs)
  have hn := saving_nonneg ha (P:=circuitGate D σ Q) (circuit_down h hp) hu W
  have ht : (fun X => testFn (circuitGate D σ Q) X * retain X) =
      fun X => testFn (circuitGate D σ Q) X * total X := by
    funext X
    by_cases he : circuitGate D σ Q X
    · unfold retain total
      rw [keep_all h (flag_subset _ _ X) he]
    · simp [testFn,he]
  have hb : (fun X => ∑ i ∈ rejected σ o (flags D Q X), w i) =
      fun X => total X - retain X := by
    funext X
    have hs : rejected σ o (flags D Q X) ⊆ flags D Q X := filter_subset _ _
    dsimp only [total,retain,kept]
    rw [sum_sdiff_eq_sub hs,sub_sub_cancel]
  rw [saving,ht] at hn
  rw [hb,law_sub']
  change _ ≤ saving W a (circuitGate D σ Q) total
  rw [saving]
  linarith

theorem gate_projection (hd : (D : Set ℕ).PairwiseDisjoint L)
    (h₁ : ∀ i ∈ D, Off (L i) (Q i)) (h : ExchangeOn σ D)
    (ha : 0 ≤ a)
    (hw : ∀ i ∈ D, saving W a (Q i) (blockPrice (Q i) (w i)) ≤
        saving W a (Q i) (countOn (L i))) :
    saving W a (circuitGate D σ Q) (fun X => ∑ i ∈ flags D Q X, w i) ≤
      saving W a (circuitGate D σ Q) (countOn (D.biUnion L)) := by
  have he : countOn (D.biUnion L) = fun X => ∑ i ∈ D, countOn (L i) X := by
    funext X
    have hd' : (D : Set ℕ).PairwiseDisjoint (fun i => L i ∩ X) :=
      fun i hi j hj h => (hd hi hj h).mono inter_subset_left inter_subset_left
    simp only [countOn,biUnion_inter,card_biUnion hd',Nat.cast_sum]
  simp only [sum_declines,he]
  rw [saving_sum D (fun i => blockPrice (Q i) (w i)),
    saving_sum D (fun i => countOn (L i))]
  exact sum_le_sum fun i hi => (circuit_channel h hd h₁ hi).preserve ha (h₁ i hi)
    (count_local _) (blockPrice.only (h₁ i hi) _) (hw i hi)


end
end Flagship.Containers.Routing
