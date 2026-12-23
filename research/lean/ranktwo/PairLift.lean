import PairExact
import WindowScale

/-!
# A strict price increase under uniform cloning
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}
variable {U : Finset V} {G : Graph V} {p q x δ : ℝ} {n m j : ℕ}
open Precision Profile Real
open scoped FinsetFamily

omit [DecidableEq V] in
theorem scaled_cost (hq : 0 < q) (hp : q < p) (hc : Costly H (fun _ => q) T) :
    Costly H (fun _ => p) (p*T/q) := by
  apply lower (fun _ => hq.trans hp)
  intro G hg
  apply (div_le_iff₀' hq).mpr
  exact (mul_le_mul_of_nonneg_left (hc G (to_hits hg))
    (hq.trans hp).le).trans (Window.bill_ratio hg hq.le hp.le)

theorem Bip.rename (h : Bip H W) {I : Type*} [DecidableEq I] (e : V ↪ I) :
    Bip (renamed e H) (W.map e) := by
  obtain ⟨L,R,rfl,hd,h⟩ := h
  refine ⟨L.map e,R.map e,map_union _ _,?_,?_⟩
  · rw [disjoint_left]
    intro i hi hj
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    obtain ⟨u,hu,he⟩ := mem_map.mp hj
    exact disjoint_left.mp hd hv (e.injective he ▸ hu)
  intro E he
  obtain ⟨F,hf,rfl⟩ := mem_image.mp he
  obtain ⟨i,hi,j,hj,rfl⟩ := h F hf
  exact ⟨e i,mem_map_of_mem _ hi,e j,mem_map_of_mem _ hj,by simp⟩

variable [Fintype V]

theorem Bip.clone (h : Bip H W) (n : ℕ) :
    Bip (blow H n) (W ×ˢ univ) := by
  obtain ⟨L,R,rfl,hd,h⟩ := h
  refine ⟨L ×ˢ univ,R ×ˢ univ,?_,disjoint_product.mpr (.inl hd),?_⟩
  · ext
    simp
  intro E he
  obtain ⟨F,hf,a,rfl⟩ := in_blow.mp he
  obtain ⟨i,hi,j,hj,rfl⟩ := h F hf
  exact ⟨(i,a i),mem_product.mpr ⟨hi,mem_univ _⟩,(j,a j),
    mem_product.mpr ⟨hj,mem_univ _⟩,by simp [copy]⟩

theorem clone_law (hn : 0 < n) (H : Graph V) (W : Finset V) (a : ℝ) :
    coin (W ×ˢ univ) (chance (a/n)) (okay (blow H n)) = Routing.law W a (okay H) := by
  have he : exp (a/n)^n = exp a := by
    rw [←exp_nat_mul,mul_div_cancel₀ _ (by positivity)]
  rw [Dyad.bernoulli_law (chance_top _),chance,sub_sub_cancel,Real.log_exp,neg_neg]
  unfold Routing.law op
  rw [card_product,card_univ,Fintype.card_fin,Nat.mul_comm,pow_mul,he]
  have hs (D : Finset (V × Fin n)) : okay (blow H n) D = okay H (downstairs D) := by
    simp only [okay,blow_legal _ hn]
  simp_rw [hs]
  rw [collapse W n _ (okay H),odds_one,he]
  rfl

end
end Flagship.Containers.Routing.Pair
