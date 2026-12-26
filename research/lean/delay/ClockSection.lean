import ClockTrial

/-!
# Relative entropy of sections under independent red and blue coordinates
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
open Erasure (IdealOn Inside)

open Erasure (afterSet after_mem)

section
structure Split (p a b : V → ℝ) : Prop where
  fst : 0 ≺ a
  fst_lt : a ≺ 1
  snd : 0 ≺ b
  snd_lt : b ≺ 1
  total : p = a+(1-a)*b

theorem Split.rem (hp : p ≺ 1) (ha : 0 ≺ a) (ha' : a ≺ p) :
    Split p a (remProb p a) :=
  ⟨ha,ha'.trans hp,rem_pos ha' hp,rem_lt ha' hp,rem_add (ha'.trans hp) p⟩

theorem Split.coord (hs : Split p a b) (i : V) : Erasure.Split (p i) (a i) (b i) :=
  ⟨hs.fst i,hs.fst_lt i,hs.snd i,hs.snd_lt i,congrFun hs.total i⟩

theorem Split.explicit (hs : Split p a b) : remProb p a = b :=
  funext fun i => (hs.coord i).explicit

theorem Split.gap (hs : Split p a b) : a ≺ p := fun i => (hs.coord i).gap

def redRate (b : V → ℝ) := fun i => Erasure.redRate (b i)

theorem Split.gamma_pos (hs : Split p a b) : 0 ≺ redRate b :=
  fun i => (hs.coord i).gamma_pos

theorem Split.gamma_le (hs : Split p a b) : redRate b ≤ eighth :=
  fun i => (hs.coord i).gamma_le

theorem Split.survive (hs : Split p a b) :
    p*eighth = a*redRate b+(1-a*redRate b)*(b*eighth) :=
  funext fun i => (hs.coord i).survive

variable [DecidableEq V]

def blue (W : Finset V) (b : V → ℝ) (f : Finset V → ℝ) (X : Finset V) :=
  unitize W b (fun Y => f (X ∪ Y))

theorem Split.margin (hs : Split p a b) (hf : Density W p f) :
    Density W a (Vertex.margin W b f) :=
  hf.margin hs.fst hs.fst_lt hs.snd hs.snd_lt hs.total

theorem Split.blue (hs : Split p a b) (hf : Density W p f) (hx : X ⊆ W)
    (hh : 0 < Vertex.margin W b f X) : Density W b (Vertex.blue W b f X) :=
  normal hs.snd hs.snd_lt (fun _ hy => hf.nn _ (union_subset hx hy)) hh
end

section
variable [DecidableEq V]

theorem Split.cond (hs : Split p a b) (hf : Density W p f) (hx : X ⊆ W)
    (l : Finset V → ℝ) :
    Vertex.margin W b f X * ex W b (Vertex.blue W b f X) l =
      ex W b (fun Y => f (X ∪ Y)) l := by
  have he : ∀ Y ⊆ W, Vertex.margin W b f X * Vertex.blue W b f X Y = f (X ∪ Y) := by
    intro Y hy
    rcases (hs.margin hf).nn X hx |>.eq_or_lt with h|h
    · have hn : f (X ∪ Y) ≤ 0 := by
        by_contra! hp
        have hh : 0 < Vertex.margin W b f X :=
          avg_positive_at hs.snd hs.snd_lt (fun _ hz => hf.nn _ (union_subset hx hz)) hy hp
        exact hh.ne h
      rw [←h,zero_mul]
      exact le_antisymm (hf.nn _ (union_subset hx hy)) hn
    exact mul_div_cancel₀ _ h.ne'
  unfold ex
  rw [←avg_scale]
  refine avg_congr (fun Y hy => ?_) _
  rw [←mul_assoc,he Y hy]

theorem Split.joint (hs : Split p a b) (hf : Density W p f)
    (φ : Finset V → Finset V → ℝ) :
    Vertex.ex W a (Vertex.margin W b f) (fun X =>
      Vertex.ex W b (Vertex.blue W b f X) (φ X)) =
    avg W a (fun X => Vertex.ex W b (fun Y => f (X ∪ Y)) (φ X)) :=
  avg_congr (fun X hx => hs.cond hf hx (φ X)) _

theorem Split.union (hs : Split p a b) (hf : Density W p f) (l : Finset V → ℝ) :
    Vertex.ex W a (Vertex.margin W b f) (fun X =>
      Vertex.ex W b (Vertex.blue W b f X) (fun Y => l (X ∪ Y))) =
      Vertex.ex W p f l := by
  rw [hs.joint hf (fun X Y => l (X ∪ Y))]
  exact pair_union hs.total _ (fun Z => f Z*l Z)

theorem Split.inside (hs : Split p a b) (ht : Trial W P p K f) :
    Inside W K (Vertex.margin W b f) := by
  intro X hx hh
  obtain ⟨Y,hy,hY⟩ := avg_witness hs.snd hs.snd_lt hh
  exact ht.ideal.lower subset_union_left (ht.inside _ (union_subset hx hy) hY)

theorem Split.after (hs : Split p a b) (ht : Trial W P p K f) (hb : Room P b)
    (hx : X ⊆ W) (hh : 0 < Vertex.margin W b f X) :
    Trial W P b (afterSet K X) (Vertex.blue W b f X) := by
  have hg := ht.ideal.after (hs.inside ht _ hx hh)
  refine ⟨hb,hg,hs.blue ht.prob hx hh,?_⟩
  intro Y hy hY
  exact (after_mem ht.ideal).mpr (ht.inside _ (union_subset hx hy) ((normal_pos hh).mp hY))
end

section
variable [DecidableEq V]

theorem Split.chain (hs : Split p a b) (hf : Density W p f) :
    ent W p f = ent W a (Vertex.margin W b f) + ex W a (Vertex.margin W b f)
      (fun X => ent W b (Vertex.blue W b f X)) := by
  unfold ent
  rw [←hs.union hf (fun X => log (f X)),←ex_plus]
  refine ex_congr (fun X hx hm => ?_) (hs.margin hf)
  have hh := hs.blue hf hx hm
  rw [←hh.const (log (Vertex.margin W b f X)),←ex_plus]
  refine ex_congr (fun Y hy hY => ?_) hh
  have hh' : 0 < f (X ∪ Y) := (normal_pos hm).mp hY
  change log (f (X ∪ Y)) =
    log (Vertex.margin W b f X) + log (f (X ∪ Y)/Vertex.margin W b f X)
  rw [log_div hh'.ne' hm.ne']
  ring

def observe (b : V → ℝ) (l : Finset V → ℝ) (X Y : Finset V) :=
  avg X (redRate b) (fun R => avg Y eighth (fun B => l (R ∪ B)))

theorem Split.observed (hs : Split p a b) (hf : Density W p f) (l : Finset V → ℝ) :
    ex W a (Vertex.margin W b f) (fun X =>
      ex W b (Vertex.blue W b f X) (observe b l X)) =
      ex W (p*eighth) (proj W p eighth f) l := by
  rw [hs.joint hf (observe b l),proj_ex hf e_lt]
  have he := combine hs.total hs.survive W (fun X S => f X * l S)
  simp only [color,avg_scale] at he
  refine Eq.trans ?_ he
  refine avg_congr (fun X hx => ?_) a
  rw [avg_comm X W]
  unfold ex observe
  simp only [avg_scale]
end

section
variable [DecidableEq V]

def later (W : Finset V) (b : V → ℝ) (l : Finset V → ℝ) (R : Finset V) :=
  log (avg W (b*eighth) (fun T => exp (l (R ∪ T))))

theorem Split.later_sum (hs : Split p a b) (W : Finset V) (l : Finset V → ℝ) :
    avg W (a*redRate b) (fun R => exp (later W b l R)) =
      avg W (p*eighth) (fun X => exp (l X)) := by
  have hh : ∀ R, exp (later W b l R) = avg W (b*eighth) (fun T => exp (l (R ∪ T))) :=
    fun R => exp_log (avg_pos (times_pos hs.snd e_pos)
      ((mul_rate hs.snd e_lt).trans hs.snd_lt) (fun _ _ => exp_pos _))
  rw [avg_congr (fun R _ => hh R)]
  exact pair_union hs.survive W (fun X => exp (l X))

theorem Split.conditional (hs : Split p a b) (hf : Density W b f)
    (X : Finset V) (l : Finset V → ℝ) :
    ex W b f (observe b l X) ≤
      ent W (b*eighth) (proj W b eighth f) + avg X (redRate b) (later W b l) := by
  have he : ex W b f (observe b l X) =
      avg X (redRate b) (fun R =>
        ex W (b*eighth) (proj W b eighth f) (fun T => l (R ∪ T))) := by
    simp only [proj_ex hf e_lt]
    unfold ex observe
    rw [avg_comm X W]
    simp only [avg_scale]
  rw [he,←avg_const X (redRate b) (ent W (b*eighth) (proj W b eighth f)),←avg_plus]
  refine avg_le hs.gamma_pos.le (tiny_lt hs.gamma_le).le ?_
  intro R _
  exact dual_le (hf.proj e_pos e_lt) (fun T => l (R ∪ T))

theorem Split.thin_chain (hs : Split p a b) (hf : Density W p f) :
    ent W (p*eighth) (proj W p eighth f) ≤ ent W a (Vertex.margin W b f)/8 +
      ex W a (Vertex.margin W b f) (fun X =>
        ent W (b*eighth) (proj W b eighth (Vertex.blue W b f X))) := by
  have ha := hs.margin hf
  refine dual_bound (hf.proj e_pos e_lt) (fun l => ?_)
  rw [←hs.observed hf]
  have hh := ha.le (g:=fun X => ex W b (Vertex.blue W b f X) (observe b l X))
    (h:=fun X => ent W (b*eighth) (proj W b eighth (Vertex.blue W b f X)) +
      avg X (redRate b) (later W b l))
    (fun X hx hm => hs.conditional (hs.blue hf hx hm) X l)
  rw [ex_plus] at hh
  have hu := dual_thin ha hs.gamma_pos hs.gamma_le (later W b l)
  rw [hs.later_sum] at hu
  linarith
end

section
variable [DecidableEq V]

theorem Split.carry (hs : Split p a b) (ht : Trial W P p K f) :
    ex W a (Vertex.margin W b f) (fun X =>
      action W P b (afterSet K X) (Vertex.blue W b f X)) ≤ action W P p K f := by
  have ha := hs.margin ht.prob
  have hl : ex W a (Vertex.margin W b f)
      (fun X => log (mass W (P/16) (afterSet K X))) ≤ log (mass W (P/16) K) := by
    refine ha.upper (fun X hx hh => ?_)
    have hi : 0 ≺ P / 16 := ht.times.ref_pos
    have hu : P / 16 ≺ 1 := ht.times.ref_lt
    have hg := ht.ideal.after (hs.inside ht _ hx hh)
    exact log_le_log (mass_pos hg hi hu) (mass_le hi hu (filter_subset _ _))
  unfold action
  rw [ex_plus,ex_minus,ex_scale,ex_scale]
  linarith [hs.thin_chain ht.prob,hs.chain ht.prob,ent_nn ha]

theorem Split.future_ent (hs : Split p a b) (ht : Trial W P p K f) :
    ex W a (Vertex.margin W b f) (fun X => ent W b (Vertex.blue W b f X)) ≤
      2 * action W P p K f := by
  linarith [hs.chain ht.prob,ent_nn (hs.margin ht.prob),ht.lower]
end

end
end Flagship.Containers.Routing.Vertex
