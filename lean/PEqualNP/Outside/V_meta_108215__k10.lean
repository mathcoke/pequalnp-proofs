import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_108215__k10_aux.Floor

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

set_option maxRecDepth 4000 in
theorem compile_pos (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

end PEqualNP.Outside.V_meta_108215__k10_aux.Floor

namespace PEqualNP.Outside.V_meta_108215__k10_aux.Free
open PEqualNP.Outside.V_meta_108215__k10_aux.Floor
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def samples : List W := [
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256)]

def probe (next : Nat → List W → Bool) (extra : Nat) (ws : List W) : Bool :=
  (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a,b,r) => dispatch extra next a b r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem probe_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    {k extra : Nat} (ws : List W) (next : Nat → List W → Bool) (hn : ws.Nodup)
    (room : extra + ws.length = k + 2) (h : live basicOps g (k+1) ws.toFinset)
    (hnext : ∀ (w : List W) (e : Nat), w.Nodup → e+w.length=k+1 →
      live basicOps g k w.toFinset → next e w = true) : probe next extra ws = true := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · rcases hg with rfl | rfl <;> simp [probe, singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra next a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps g k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      apply dispatch_complete (k := k) (extra := extra) next hop hk (by omega) (by omega) (cuts_full hg hl)
      apply hnext _ _ hnd _ hl
      simp; omega
    simp only [probe, Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def front0 : List W := [
(0x0000000000000000#64 ++ 0x0000024020081062#64 ++ 0xffffffffffffffff#64 ++ 0xc0001b9c20884063#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject0 : optimized 6 (7-front0.length) front0 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live0 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front0.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front0 (7-front0.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject0] at yes
  contradiction

def front1 : List W := [
(0x0000000000000000#64 ++ 0x0000200080410222#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject1 : optimized 6 (7-front1.length) front1 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live1 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front1.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front1 (7-front1.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject1] at yes
  contradiction

def front2 : List W := [
(0x0000000000000000#64 ++ 0x0000200080510222#64 ++ 0x0000000000000000#64 ++ 0x0000000000000000#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject2 : optimized 6 (7-front2.length) front2 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live2 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front2.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front2 (7-front2.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject2] at yes
  contradiction

def front3 : List W := [
(0x0000000000000000#64 ++ 0x0000800000602022#64 ++ 0x0000000000000000#64 ++ 0x0000140001600002#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject3 : optimized 6 (7-front3.length) front3 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live3 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front3.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front3 (7-front3.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject3] at yes
  contradiction

def front4 : List W := [
(0x0000000000000000#64 ++ 0x0001000000808022#64 ++ 0x0000000000000000#64 ++ 0x0000180000800002#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject4 : optimized 6 (7-front4.length) front4 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live4 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front4.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front4 (7-front4.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject4] at yes
  contradiction

def front5 : List W := [
(0x0000000000000000#64 ++ 0x0002000000e0a200#64 ++ 0x0000000000000000#64 ++ 0x0000200001e00000#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject5 : optimized 6 (7-front5.length) front5 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live5 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front5.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front5 (7-front5.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject5] at yes
  contradiction

def front6 : List W := [
(0x0000000000000000#64 ++ 0x0011ac00c6110036#64 ++ 0x0000000000000000#64 ++ 0x00001c0000010012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject6 : optimized 6 (7-front6.length) front6 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live6 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front6.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front6 (7-front6.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject6] at yes
  contradiction

def front7 : List W := [
(0x0000000000000000#64 ++ 0x0012ac00c6712214#64 ++ 0x0000000000000000#64 ++ 0x0000240001610010#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject7 : optimized 6 (7-front7.length) front7 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live7 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front7.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front7 (7-front7.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject7] at yes
  contradiction

def front8 : List W := [
(0x0000000000000000#64 ++ 0x00132c00c6918214#64 ++ 0x0000000000000000#64 ++ 0x0000280000810010#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject8 : optimized 6 (7-front8.length) front8 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live8 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front8.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front8 (7-front8.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject8] at yes
  contradiction

def front9 : List W := [
(0x0000000000000000#64 ++ 0x00138c0046a0a014#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject9 : optimized 6 (7-front9.length) front9 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live9 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front9.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front9 (7-front9.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject9] at yes
  contradiction

def front10 : List W := [
(0x0000000000000000#64 ++ 0x00138c0046b0a014#64 ++ 0x0000000000000000#64 ++ 0x0000000000000000#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject10 : optimized 6 (7-front10.length) front10 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live10 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front10.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front10 (7-front10.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject10] at yes
  contradiction

def front11 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0040012211480862#64 ++ 0xffffffffffffffff#64 ++ 0xc000179b11684063#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject11 : optimized 6 (7-front11.length) front11 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live11 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front11.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front11 (7-front11.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject11] at yes
  contradiction

def front12 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0040036231481a40#64 ++ 0xffffffffffffffff#64 ++ 0xc20023e001e81a01#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject12 : optimized 6 (7-front12.length) front12 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live12 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front12.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front12 (7-front12.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject12] at yes
  contradiction

def front13 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x00402362b1491a62#64 ++ 0x0000000000000000#64 ++ 0x0200000030005a60#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject13 : optimized 6 (7-front13.length) front13 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live13 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front13.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front13 (7-front13.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject13] at yes
  contradiction

def front14 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x08c0812211602800#64 ++ 0x0000000000000000#64 ++ 0x0ce4040313622080#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject14 : optimized 6 (7-front14.length) front14 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live14 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front14.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front14 (7-front14.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject14] at yes
  contradiction

def front15 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0a928c004630241c#64 ++ 0x0000000000000000#64 ++ 0x0cf7c0000212248c#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject15 : optimized 6 (7-front15.length) front15 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live15 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front15.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front15 (7-front15.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject15] at yes
  contradiction

def front16 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0ac0212291510e08#64 ++ 0x0000000000000000#64 ++ 0x0e00000010101e00#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject16 : optimized 6 (7-front16.length) front16 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live16 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front16.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front16 (7-front16.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject16] at yes
  contradiction

def front17 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x0ac2012211602e08#64 ++ 0x0000000000000000#64 ++ 0x02f0206001603a88#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject17 : optimized 6 (7-front17.length) front17 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live17 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front17.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front17 (7-front17.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject17] at yes
  contradiction

def front18 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x1400201080114022#64 ++ 0x0000000000000000#64 ++ 0x3c00000030104460#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject18 : optimized 6 (7-front18.length) front18 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live18 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front18.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front18 (7-front18.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject18] at yes
  contradiction

def front19 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x1400201080114022#64 ++ 0x0000000000000000#64 ++ 0x3c00000030104460#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject19 : optimized 6 (7-front19.length) front19 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live19 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front19.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front19 (7-front19.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject19] at yes
  contradiction

def front20 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x1520d09500064022#64 ++ 0x0000000000000000#64 ++ 0x0c04141b12024062#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject20 : optimized 6 (7-front20.length) front20 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live20 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front20.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front20 (7-front20.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject20] at yes
  contradiction

def front21 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x1521509500064022#64 ++ 0x0000000000000000#64 ++ 0x3008181c24044062#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject21 : optimized 6 (7-front21.length) front21 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live21 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front21.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front21 (7-front21.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject21] at yes
  contradiction

def front22 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x1531dc9546164014#64 ++ 0x0000000000000000#64 ++ 0x3c0fc00006160404#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject22 : optimized 6 (7-front22.length) front22 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live22 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front22.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front22 (7-front22.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject22] at yes
  contradiction

def front23 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x1cc0013211484862#64 ++ 0x0000000000000000#64 ++ 0x0c00000010004060#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject23 : optimized 6 (7-front23.length) front23 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live23 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front23.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front23 (7-front23.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject23] at yes
  contradiction

def front24 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x2001024028809000#64 ++ 0x0000000000000000#64 ++ 0x310808042c848100#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject24 : optimized 6 (7-front24.length) front24 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live24 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front24.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front24 (7-front24.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject24] at yes
  contradiction

def front25 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x22002240a8111608#64 ++ 0x0000000000000000#64 ++ 0x3200000020101e00#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject25 : optimized 6 (7-front25.length) front25 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live25 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front25.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front25 (7-front25.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject25] at yes
  contradiction

def front26 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x2202024028809608#64 ++ 0x0000000000000000#64 ++ 0x0310206008809b08#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject26 : optimized 6 (7-front26.length) front26 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live26 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front26.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front26 (7-front26.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject26] at yes
  contradiction

def front27 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x22130c004e90841c#64 ++ 0x0000000000000000#64 ++ 0x311bc0000c14850c#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject27 : optimized 6 (7-front27.length) front27 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live27 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front27.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front27 (7-front27.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject27] at yes
  contradiction

def front28 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x2ac0036239481e48#64 ++ 0x0000000000000000#64 ++ 0x0200000000001a00#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject28 : optimized 6 (7-front28.length) front28 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live28 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front28.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front28 (7-front28.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject28] at yes
  contradiction

def front29 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x2ac0036239481e48#64 ++ 0x0000000000000000#64 ++ 0x0200000000001a00#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject29 : optimized 6 (7-front29.length) front29 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live29 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front29.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front29 (7-front29.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject29] at yes
  contradiction

def front30 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3400025028085062#64 ++ 0x0000000000000000#64 ++ 0x3000000020004060#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject30 : optimized 6 (7-front30.length) front30 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live30 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front30.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front30 (7-front30.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject30] at yes
  contradiction

def front31 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3e80001008104408#64 ++ 0x0000000000000000#64 ++ 0x3c00000000100400#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject31 : optimized 6 (7-front31.length) front31 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live31 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front31.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front31 (7-front31.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject31] at yes
  contradiction

def front32 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec0037239085c48#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject32 : optimized 6 (7-front32.length) front32 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live32 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front32.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front32 (7-front32.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject32] at yes
  contradiction

def front33 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ed3af72fff9fe7e#64 ++ 0x0000000000000000#64 ++ 0x3e003c0031f15e72#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject33 : optimized 6 (7-front33.length) front33 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live33 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front33.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front33 (7-front33.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject33] at yes
  contradiction

def front34 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xc00e000800a0a181#64 ++ 0xffffffffffffffff#64 ++ 0xc1f023e009e8a189#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject34 : optimized 6 (7-front34.length) front34 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live34 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front34.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front34 (7-front34.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject34] at yes
  contradiction

def front35 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xc12cd08d00262181#64 ++ 0xffffffffffffffff#64 ++ 0xc0e4179b036a2083#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject35 : optimized 6 (7-front35.length) front35 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live35 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front35.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front35 (7-front35.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject35] at yes
  contradiction

def front36 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xc12d508d00868181#64 ++ 0xffffffffffffffff#64 ++ 0xc1081b9c0c8c8103#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject36 : optimized 6 (7-front36.length) front36 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live36 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front36.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front36 (7-front36.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject36] at yes
  contradiction

def front37 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xc13fdc8d46a6a195#64 ++ 0x0000000000000000#64 ++ 0x01ffc0000e06a18c#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject37 : optimized 6 (7-front37.length) front37 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live37 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front37.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front37 (7-front37.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject37] at yes
  contradiction

def front38 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xc8cc012a116829c1#64 ++ 0xffffffffffffffff#64 ++ 0xc0e0038001682081#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject38 : optimized 6 (7-front38.length) front38 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live38 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front38.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front38 (7-front38.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject38] at yes
  contradiction

def front39 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xd52c509d000e41e3#64 ++ 0xffffffffffffffff#64 ++ 0xc000139800084063#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject39 : optimized 6 (7-front39.length) front39 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live39 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front39.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front39 (7-front39.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject39] at yes
  contradiction

def front40 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddacd09d00266181#64 ++ 0x0000000000000000#64 ++ 0x0ce4000002022080#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject40 : optimized 6 (7-front40.length) front40 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live40 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front40.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front40 (7-front40.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject40] at yes
  contradiction

def front41 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddec51bf110e49c1#64 ++ 0xffffffffffffffff#64 ++ 0xcce4039b120a60e1#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject41 : optimized 6 (7-front41.length) front41 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live41 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front41.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front41 (7-front41.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject41] at yes
  contradiction

def front42 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddec51bf110e49c1#64 ++ 0xffffffffffffffff#64 ++ 0xcce4039b120a60e1#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject42 : optimized 6 (7-front42.length) front42 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live42 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front42.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front42 (7-front42.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject42] at yes
  contradiction

def front43 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddfffdbfd7ffebf7#64 ++ 0xffffffffffffffff#64 ++ 0xcce43f9b13eb60f3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject43 : optimized 6 (7-front43.length) front43 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live43 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front43.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front43 (7-front43.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject43] at yes
  contradiction

def front44 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xe00c0248288891c1#64 ++ 0xffffffffffffffff#64 ++ 0xc100038008888101#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject44 : optimized 6 (7-front44.length) front44 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live44 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front44.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front44 (7-front44.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject44] at yes
  contradiction

def front45 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xea8e000808a0a589#64 ++ 0x0000000000000000#64 ++ 0x01f000000800a188#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject45 : optimized 6 (7-front45.length) front45 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live45 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front45.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front45 (7-front45.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject45] at yes
  contradiction

def front46 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeacc036a39081dc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f003e00808bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject46 : optimized 6 (7-front46.length) front46 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live46 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front46.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front46 (7-front46.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject46] at yes
  contradiction

def front47 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeacc036a39081dc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f003e00808bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject47 : optimized 6 (7-front47.length) front47 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live47 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front47.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front47 (7-front47.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject47] at yes
  contradiction

def front48 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeadfaf6afff9bfff#64 ++ 0xffffffffffffffff#64 ++ 0xc3f03fe009e9bb9b#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject48 : optimized 6 (7-front48.length) front48 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live48 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front48.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front48 (7-front48.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject48] at yes
  contradiction

def front49 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52c52dd280e51c1#64 ++ 0xffffffffffffffff#64 ++ 0xf108039c2c0cc161#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject49 : optimized 6 (7-front49.length) front49 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live49 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front49.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front49 (7-front49.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject49] at yes
  contradiction

def front50 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52c52dd280e51c1#64 ++ 0xffffffffffffffff#64 ++ 0xf108039c2c0cc161#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject50 : optimized 6 (7-front50.length) front50 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live50 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front50.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front50 (7-front50.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject50] at yes
  contradiction

def front51 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d509d0886c181#64 ++ 0x0000000000000000#64 ++ 0x310800000c048100#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject51 : optimized 6 (7-front51.length) front51 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live51 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front51.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front51 (7-front51.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject51] at yes
  contradiction

def front52 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf53ffeddeefff3f7#64 ++ 0xffffffffffffffff#64 ++ 0xf1083f9c2dedc173#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject52 : optimized 6 (7-front52.length) front52 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live52 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front52.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front52 (7-front52.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject52] at yes
  contradiction

def front53 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xfdedd3ff39eef9e3#64 ++ 0xffffffffffffffff#64 ++ 0xfdec1f9f3feee1e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject53 : optimized 6 (7-front53.length) front53 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live53 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front53.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front53 (7-front53.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject53] at yes
  contradiction

def front54 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xfece237ab9f9ffeb#64 ++ 0xffffffffffffffff#64 ++ 0xfff023e039f8ffe9#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject54 : optimized 6 (7-front54.length) front54 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live54 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front54.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front54 (7-front54.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject54] at yes
  contradiction

def front55 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffac509d08064589#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject55 : optimized 6 (7-front55.length) front55 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live55 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front55.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front55 (7-front55.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject55] at yes
  contradiction

def front56 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdedd6ebef5ff#64 ++ 0xffffffffffffffff#64 ++ 0xfdffdb9c2e9ee5ef#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject56 : optimized 6 (7-front56.length) front56 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live56 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front56.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front56 (7-front56.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject56] at yes
  contradiction

def front57 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbffc9dcef7e7bf#64 ++ 0x0000000000000000#64 ++ 0x3dfffc000ff7a59e#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject57 : optimized 6 (7-front57.length) front57 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live57 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front57.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front57 (7-front57.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject57] at yes
  contradiction

def front58 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffecf3ffb97f7feb#64 ++ 0xffffffffffffffff#64 ++ 0xfee4179b337a7ee3#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject58 : optimized 6 (7-front58.length) front58 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live58 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front58.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front58 (7-front58.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject58] at yes
  contradiction

def front59 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffed73ffb9dfdfeb#64 ++ 0xffffffffffffffff#64 ++ 0xff081b9c3c9cdf63#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject59 : optimized 6 (7-front59.length) front59 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live59 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front59.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front59 (7-front59.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject59] at yes
  contradiction

def front60 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffeed3ff39eeffeb#64 ++ 0xffffffffffffffff#64 ++ 0xcff437fb1beafbeb#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject60 : optimized 6 (7-front60.length) front60 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live60 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front60.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front60 (7-front60.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject60] at yes
  contradiction

def front61 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffef53ff39eeffeb#64 ++ 0xffffffffffffffff#64 ++ 0xf3f83bfc2decfbeb#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject61 : optimized 6 (7-front61.length) front61 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live61 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front61.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front61 (7-front61.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject61] at yes
  contradiction

def front62 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffddbf5ffeedff#64 ++ 0xffffffffffffffff#64 ++ 0xfdffd79b1f7ee5ef#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject62 : optimized 6 (7-front62.length) front62 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live62 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front62.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front62 (7-front62.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject62] at yes
  contradiction

def front63 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffdfff7ffeffdd#64 ++ 0xffffffffffffffff#64 ++ 0xffffe3e00ffebf8d#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject63 : optimized 6 (7-front63.length) front63 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live63 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front63.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front63 (7-front63.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject63] at yes
  contradiction

def front64 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0x0000000000000000#64 ++ 0x3fffc0003e16ffec#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject64 : optimized 6 (7-front64.length) front64 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live64 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front64.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front64 (7-front64.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject64] at yes
  contradiction

def front65 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf53ffeddeefff3f7#64 ++ 0xffffffffffffffff#64 ++ 0xf1083f9c2dedc173#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject65 : optimized 6 (7-front65.length) front65 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live65 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front65.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front65 (7-front65.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject65] at yes
  contradiction

def front66 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddecd1bf116e69e3#64 ++ 0xffffffffffffffff#64 ++ 0xcce4179b136a60e3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeadfaf6afff9bfff#64 ++ 0xffffffffffffffff#64 ++ 0xc3f03fe009e9bb9b#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject66 : optimized 6 (7-front66.length) front66 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live66 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front66.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front66 (7-front66.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject66] at yes
  contradiction

def front67 : List W := [
(0x0000000000000000#64 ++ 0x0013ac00c6f1a236#64 ++ 0x0000000000000000#64 ++ 0x00003c0001e10012#64: BitVec 256),
(0x0000000000000000#64 ++ 0x3ec02372b9595e6a#64 ++ 0x0000000000000000#64 ++ 0x3e00000030105e60#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xddfffdbfd7ffebf7#64 ++ 0xffffffffffffffff#64 ++ 0xcce43f9b13eb60f3#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xeace036a39e8bfc9#64 ++ 0xffffffffffffffff#64 ++ 0xc3f023e009e8bb89#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xf52d52dd288ed1e3#64 ++ 0xffffffffffffffff#64 ++ 0xf1081b9c2c8cc163#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffbfdc9d4eb6e59d#64 ++ 0x0000000000000000#64 ++ 0x3dffc0000e16a58c#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject67 : optimized 6 (7-front67.length) front67 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live67 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 6 front67.toFinset := by
  intro h
  have yes := optimized_complete hg 6 front67 (7-front67.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject67] at yes
  contradiction

def cache : List (List W) := [front0, front1, front2, front3, front4, front5, front6, front7, front8, front9, front10, front11, front12, front13, front14, front15, front16, front17, front18, front19, front20, front21, front22, front23, front24, front25, front26, front27, front28, front29, front30, front31, front32, front33, front34, front35, front36, front37, front38, front39, front40, front41, front42, front43, front44, front45, front46, front47, front48, front49, front50, front51, front52, front53, front54, front55, front56, front57, front58, front59, front60, front61, front62, front63, front64, front65, front66, front67]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cache_sound {g : W} (hg : g = goal ∨ g = ~~~goal)
    (ws : List W) (hm : ws ∈ cache) : ¬ live basicOps g 6 ws.toFinset := by
  simp only [cache,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_live0 hg
  · exact no_live1 hg
  · exact no_live2 hg
  · exact no_live3 hg
  · exact no_live4 hg
  · exact no_live5 hg
  · exact no_live6 hg
  · exact no_live7 hg
  · exact no_live8 hg
  · exact no_live9 hg
  · exact no_live10 hg
  · exact no_live11 hg
  · exact no_live12 hg
  · exact no_live13 hg
  · exact no_live14 hg
  · exact no_live15 hg
  · exact no_live16 hg
  · exact no_live17 hg
  · exact no_live18 hg
  · exact no_live19 hg
  · exact no_live20 hg
  · exact no_live21 hg
  · exact no_live22 hg
  · exact no_live23 hg
  · exact no_live24 hg
  · exact no_live25 hg
  · exact no_live26 hg
  · exact no_live27 hg
  · exact no_live28 hg
  · exact no_live29 hg
  · exact no_live30 hg
  · exact no_live31 hg
  · exact no_live32 hg
  · exact no_live33 hg
  · exact no_live34 hg
  · exact no_live35 hg
  · exact no_live36 hg
  · exact no_live37 hg
  · exact no_live38 hg
  · exact no_live39 hg
  · exact no_live40 hg
  · exact no_live41 hg
  · exact no_live42 hg
  · exact no_live43 hg
  · exact no_live44 hg
  · exact no_live45 hg
  · exact no_live46 hg
  · exact no_live47 hg
  · exact no_live48 hg
  · exact no_live49 hg
  · exact no_live50 hg
  · exact no_live51 hg
  · exact no_live52 hg
  · exact no_live53 hg
  · exact no_live54 hg
  · exact no_live55 hg
  · exact no_live56 hg
  · exact no_live57 hg
  · exact no_live58 hg
  · exact no_live59 hg
  · exact no_live60 hg
  · exact no_live61 hg
  · exact no_live62 hg
  · exact no_live63 hg
  · exact no_live64 hg
  · exact no_live65 hg
  · exact no_live66 hg
  · exact no_live67 hg

def next (_ : Nat) (ws : List W) : Bool :=
  if ws.Nodup then !(cache.any (fun front => decide (ws.toFinset = front.toFinset))) else false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem next_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (ws : List W)
    (e : Nat) (hn : ws.Nodup) (h : live basicOps g 6 ws.toFinset) : next e ws = true := by
  by_contra fail
  have bad : cache.any (fun front => decide (ws.toFinset = front.toFinset)) = true := by
    simpa [next, hn] using fail
  obtain ⟨front, hf, heq⟩ := List.any_eq_true.mp bad
  have eq : ws.toFinset = front.toFinset := of_decide_eq_true heq
  rw [eq] at h
  exact cache_sound hg front hf h

def certificateSearch (inputs : List W) : Bool := inputs.sublists.any fun ws =>
  decide (ws.length ≤ 8) && (cuts ws == -1) && probe next (8-ws.length) ws

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    (inputs : List W) (hn : inputs.Nodup) (h : build basicOps g 7 inputs.toFinset) :
    certificateSearch inputs = true := by
  classical
  obtain ⟨s, hs, hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g 7 ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have hp : probe next (8-ws.length) ws = true :=
    probe_complete hg ws next hnd (by omega) hl' (fun w e hn _ h => next_complete hg w e hn h)
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr (List.filter_sublist ..), by
    simp [sz, cuts_full hg hl', hp]⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : certificateSearch samples = false := by
  decide +kernel

namespace Concrete
def bit (k : Fin 256) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

end Concrete

def f (x : Fin 6 → Bool) : Bool :=
  (18444773615720726528 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def adaptedInputs : List W := samples

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_sample : ∀ k : Fin 256,
    f (fun i => (adaptedInputs.getD i.val 0)[k.val]) = goal[k.val] := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_init : ∀ u ∈ adaptedInputs, holds samples.toFinset u := by
  intro u hu
  exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem binary_lower (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    7 < binaryCost gs := by
  by_contra! low
  have evaluate (k : Fin 256) :
      (gs.foldl Concrete.step (adaptedInputs.map (Concrete.bit k))).getD o false = Concrete.bit k goal := by
    let x (i : Fin 6) : Bool := Concrete.bit k (adaptedInputs.getD i.val 0)
    have same : List.ofFn x = adaptedInputs.map (Concrete.bit k) := by
      apply List.ext_getElem
      · rfl
      · intro i hi hj
        have hlt : i < adaptedInputs.length := hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (adaptedInputs.map (Concrete.bit k)) = Concrete.bit k goal
    rw [←same, he]
    exact adapted_sample k
  obtain ⟨t, ht, run⟩ := compile_pos gs o hg adaptedInputs samples.toFinset adapted_init evaluate
  have lift {a b : Nat} (h : a ≤ b) (hr : build basicOps t a samples.toFinset) :
      build basicOps t b samples.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (certificate_complete ht samples (by decide +kernel) (lift low run)))

end PEqualNP.Outside.V_meta_108215__k10_aux.Free

namespace PEqualNP.Outside.V_meta_108215__k10_aux.Positive

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  try tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => if ws.Nodup then (ws == [goal] || ws == [~~~goal]) else false
  | k + 1, extra, ws => if ws.Nodup then
      (ws == [goal] || ws == [~~~goal]) ||
      (pairs ws).any (fun (a,b,r) => dispatch extra (optimized k) a b r)
    else false

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, hn, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, hn, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, if_pos hn, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have oldx := hx
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl (.inl rfl)
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl (.inl rfl)
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases eq : x = y
  · subst y; rw [BitVec.and_self]; exact .inl (.inr (.inr ha))
  · exact .inr ⟨x,ha,y,hb,eq,x &&& y,by simp [basicOps,ops],.inr (.inr (Finset.mem_insert_self ..))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  have oldx := hx
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]; exact .inl hy
  · change reachable av (BitVec.allOnes 256 ||| y)
    rw [BitVec.allOnes_or]; exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]; exact .inl oldx
  · change reachable av (x ||| BitVec.allOnes 256)
    rw [BitVec.or_allOnes]; exact .inl (.inr (.inl rfl))
  by_cases eq : x = y
  · subst y; rw [BitVec.or_self]; exact .inl (.inr (.inr ha))
  · exact .inr ⟨x,ha,y,hb,eq,x ||| y,by simp [basicOps,ops],.inr (.inr (Finset.mem_insert_self ..))⟩

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) (hn : g.op ≠ .not) : reachable av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change op ≠ .not at hn
  have kinds : op = .and ∨ op = .or := by
    rcases hop with h | h | h
    exact Or.inl h
    exact Or.inr h
    exact False.elim (hn h)
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases kinds with rfl|rfl <;> simp only [action,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile_pos (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (hn : ∀ g ∈ gs, g.op ≠ .not)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|mem
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (fun t ht => hn t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp)) (hn g (by simp))
    change build basicOps goal (gs.length+1) av
    rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a,ha,b,hb,ne,new,op,cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩
end PEqualNP.Outside.V_meta_108215__k10_aux.Positive

namespace PEqualNP.Outside.V_meta_108215__k10_aux.Cofactor
open PEqualNP.Outside.V_meta_108215__k10_aux.Positive
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def samples : List W := [
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

def probe (next : Nat → List W → Bool) (extra : Nat) (ws : List W) : Bool :=
  (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a,b,r) => dispatch extra next a b r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem probe_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    {k extra : Nat} (ws : List W) (next : Nat → List W → Bool) (hn : ws.Nodup)
    (room : extra + ws.length = k + 2) (h : live basicOps g (k+1) ws.toFinset)
    (hnext : ∀ (w : List W) (e : Nat), w.Nodup → e+w.length=k+1 →
      live basicOps g k w.toFinset → next e w = true) : probe next extra ws = true := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · rcases hg with rfl | rfl <;> simp [probe, singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra next a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps g k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      apply dispatch_complete (k := k) (extra := extra) next hop hk (by omega) (by omega) (cuts_full hg hl)
      apply hnext _ _ hnd _ hl
      simp; omega
    simp only [probe, Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def front0 : List W := [
(0x0000000000000000#64 ++ 0x2300002040084206#64 ++ 0x0000000000000000#64 ++ 0xa000002070404002#64: BitVec 256),
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject0 : optimized 7 (8-front0.length) front0 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live0 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front0.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front0 (8-front0.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject0] at yes
  contradiction

def front1 : List W := [
(0x0000000000000000#64 ++ 0xe3028846a8180826#64 ++ 0x0000000000000000#64 ++ 0x0000000000000000#64: BitVec 256),
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject1 : optimized 7 (8-front1.length) front1 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live1 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front1.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front1 (8-front1.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject1] at yes
  contradiction

def front2 : List W := [
(0x0000000000000001#64 ++ 0x4000002008104222#64 ++ 0x0000000000000001#64 ++ 0x4000042200404002#64: BitVec 256),
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject2 : optimized 7 (8-front2.length) front2 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live2 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front2.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front2 (8-front2.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject2] at yes
  contradiction

def front3 : List W := [
(0x0000000000000001#64 ++ 0x8000000240088022#64 ++ 0x0000000000000001#64 ++ 0x8000002250400002#64: BitVec 256),
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject3 : optimized 7 (8-front3.length) front3 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live3 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front3.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front3 (8-front3.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject3] at yes
  contradiction

def front4 : List W := [
(0x0000000000000004#64 ++ 0x448112980e5214a2#64 ++ 0x0000000000000000#64 ++ 0x040320988c300420#64: BitVec 256),
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject4 : optimized 7 (8-front4.length) front4 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live4 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front4.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front4 (8-front4.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject4] at yes
  contradiction

def front5 : List W := [
(0x0000000000000006#64 ++ 0x27811208064a3486#64 ++ 0x0000000000000042#64 ++ 0x0380910400083084#64: BitVec 256),
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject5 : optimized 7 (8-front5.length) front5 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live5 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front5.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front5 (8-front5.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject5] at yes
  contradiction

def front6 : List W := [
(0x0000000000000009#64 ++ 0x100024b8090642c8#64 ++ 0x000000000000000c#64 ++ 0x0430001908320240#64: BitVec 256),
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject6 : optimized 7 (8-front6.length) front6 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live6 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front6.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front6 (8-front6.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject6] at yes
  contradiction

def front7 : List W := [
(0x0000000000000009#64 ++ 0x100124900144106a#64 ++ 0x0000000000000001#64 ++ 0x100320a207c0002a#64: BitVec 256),
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject7 : optimized 7 (8-front7.length) front7 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live7 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front7.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front7 (8-front7.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject7] at yes
  contradiction

def front8 : List W := [
(0x000000000000000c#64 ++ 0x048112280642568a#64 ++ 0x000000000000000c#64 ++ 0x0020022103c2420a#64: BitVec 256),
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject8 : optimized 7 (8-front8.length) front8 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live8 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front8.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front8 (8-front8.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject8] at yes
  contradiction

def front9 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000022#64 ++ 0x0200019808232090#64 ++ 0x0000000000000060#64 ++ 0x07c0011808302080#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject9 : optimized 7 (8-front9.length) front9 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live9 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front9.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front9 (8-front9.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject9] at yes
  contradiction

def front10 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000022#64 ++ 0x8001019200693032#64 ++ 0x0000000000000002#64 ++ 0x0003a0c004091020#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject10 : optimized 7 (8-front10.length) front10 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live10 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front10.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front10 (8-front10.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject10] at yes
  contradiction

def front11 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000002f#64 ++ 0xf783bffeaf7f7efe#64 ++ 0x000000000000006f#64 ++ 0x57f3bfff8ffb76ee#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject11 : optimized 7 (8-front11.length) front11 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live11 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front11.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front11 (8-front11.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject11] at yes
  contradiction

def front12 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004a#64 ++ 0x0801400150c8310a#64 ++ 0x0000000000000002#64 ++ 0x8800802053c8100a#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject12 : optimized 7 (8-front12.length) front12 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live12 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front12.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front12 (8-front12.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject12] at yes
  contradiction

def front13 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004a#64 ++ 0x0a00402950826388#64 ++ 0x000000000000004c#64 ++ 0x03a8410100022280#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject13 : optimized 7 (8-front13.length) front13 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live13 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front13.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front13 (8-front13.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject13] at yes
  contradiction

def front14 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000004f#64 ++ 0x7f8176b95fde77ee#64 ++ 0x000000000000004f#64 ++ 0xffbbf7bffffa76ee#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject14 : optimized 7 (8-front14.length) front14 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live14 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front14.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front14 (8-front14.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject14] at yes
  contradiction

def front15 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x1800659151a5a158#64 ++ 0x0000000000000010#64 ++ 0x0000000000048110#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject15 : optimized 7 (8-front15.length) front15 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live15 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front15.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front15 (8-front15.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject15] at yes
  contradiction

def front16 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x1800659151a5a158#64 ++ 0x0000000000000010#64 ++ 0x0000000000048110#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject16 : optimized 7 (8-front16.length) front16 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live16 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front16.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front16 (8-front16.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject16] at yes
  contradiction

def front17 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0x000000000000006e#64 ++ 0xef83dbfffefb7fbe#64 ++ 0x000000000000006e#64 ++ 0xafebfbfdfffb76ae#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject17 : optimized 7 (8-front17.length) front17 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live17 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front17.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front17 (8-front17.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject17] at yes
  contradiction

def front18 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0x000000000000006f#64 ++ 0xbf8177bb57eff7fe#64 ++ 0x000000000000005f#64 ++ 0xbbabf3e777cff3be#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject18 : optimized 7 (8-front18.length) front18 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live18 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front18.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front18 (8-front18.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject18] at yes
  contradiction

def front19 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0x000000000000006f#64 ++ 0xdc8177bb5ffff7fa#64 ++ 0x000000000000001f#64 ++ 0xdc33a6fbdfffd77a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject19 : optimized 7 (8-front19.length) front19 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live19 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front19.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front19 (8-front19.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject19] at yes
  contradiction

def front20 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0x000000000000006f#64 ++ 0xff83ffdfffffbdfe#64 ++ 0x0000000000000073#64 ++ 0x9fc3b9fedffdb5be#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject20 : optimized 7 (8-front20.length) front20 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live20 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front20.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front20 (8-front20.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject20] at yes
  contradiction

def front21 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0x027c00204800c201#64 ++ 0x0000000000000000#64 ++ 0x0000000000000000#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject21 : optimized 7 (8-front21.length) front21 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live21 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front21.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front21 (8-front21.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject21] at yes
  contradiction

def front22 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xffffffffffffff9d#64 ++ 0xf7ffbefeef5edeef#64 ++ 0xffffffffffffff8d#64 ++ 0xf43326bbfff24e6b#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject22 : optimized 7 (8-front22.length) front22 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live22 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front22.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front22 (8-front22.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject22] at yes
  contradiction

def front23 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xffffffffffffffb7#64 ++ 0xe7ff9bfeee7bfeb7#64 ++ 0xffffffffffffffe3#64 ++ 0xe7c3bdfefc797ca7#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject23 : optimized 7 (8-front23.length) front23 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live23 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front23.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front23 (8-front23.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject23] at yes
  contradiction

def front24 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xffffffffffffffdf#64 ++ 0xefffda6ffedaffaf#64 ++ 0xffffffffffffffcf#64 ++ 0xeba8d72773ca7a8f#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject24 : optimized 7 (8-front24.length) front24 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live24 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front24.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front24 (8-front24.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject24] at yes
  contradiction

def front25 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x9a7d65bb59eff3fb#64 ++ 0x000000000000007f#64 ++ 0x9fffe1fb5fffb3fa#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject25 : optimized 7 (8-front25.length) front25 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live25 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front25.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front25 (8-front25.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject25] at yes
  contradiction

def front26 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0xfb7eedfff9bfebff#64 ++ 0xfffffffffffffffd#64 ++ 0xe7fc453b7876ebd3#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject26 : optimized 7 (8-front26.length) front26 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live26 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front26.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front26 (8-front26.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject26] at yes
  contradiction

def front27 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0xfb7fedf7f9fdfb7f#64 ++ 0xffffffffffffff93#64 ++ 0xf803a4e277cdd93b#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject27 : optimized 7 (8-front27.length) front27 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live27 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front27.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front27 (8-front27.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject27] at yes
  contradiction

def front28 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0x3ffd77b95feff7df#64 ++ 0x000000000000007e#64 ++ 0xaffcd33d7bfef3de#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject28 : optimized 7 (8-front28.length) front28 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live28 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front28.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front28 (8-front28.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject28] at yes
  contradiction

def front29 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0x5efd77b95ff7f7fb#64 ++ 0x000000000000007d#64 ++ 0x57ff67bb8ff6e7fa#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject29 : optimized 7 (8-front29.length) front29 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live29 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front29.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front29 (8-front29.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject29] at yes
  contradiction

def front30 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0x000000000000007e#64 ++ 0x07fff9dd8c3fb7f4#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject30 : optimized 7 (8-front30.length) front30 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live30 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front30.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front30 (8-front30.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject30] at yes
  contradiction

def front31 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0xfb7fedf7f9fdfb7f#64 ++ 0xffffffffffffff93#64 ++ 0xf803a4e277cdd93b#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject31 : optimized 7 (8-front31.length) front31 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live31 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front31.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front31 (8-front31.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject31] at yes
  contradiction

def front32 : List W := [
(0x000000000000000d#64 ++ 0x548136b80f5656ea#64 ++ 0x000000000000000d#64 ++ 0x543326bb8ff2466a#64: BitVec 256),
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xffffffffffffffdf#64 ++ 0xefffda6ffedaffaf#64 ++ 0xffffffffffffffcf#64 ++ 0xeba8d72773ca7a8f#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject32 : optimized 7 (8-front32.length) front32 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live32 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front32.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front32 (8-front32.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject32] at yes
  contradiction

def front33 : List W := [
(0x0000000000000026#64 ++ 0xe7839bdeae7b3cb6#64 ++ 0x0000000000000062#64 ++ 0x07c3b9dc8c3934a4#64: BitVec 256),
(0x000000000000004e#64 ++ 0x2f81522956ca778e#64 ++ 0x000000000000004e#64 ++ 0xaba8d32573ca728e#64: BitVec 256),
(0x000000000000006b#64 ++ 0x9801659351edb17a#64 ++ 0x0000000000000013#64 ++ 0x9803a0e257cd913a#64: BitVec 256),
(0xffffffffffffff91#64 ++ 0xe37e8866e818ca27#64 ++ 0xffffffffffffff81#64 ++ 0xe000042270404803#64: BitVec 256),
(0xffffffffffffff9d#64 ++ 0xf7ffbefeef5edeef#64 ++ 0xffffffffffffff8d#64 ++ 0xf43326bbfff24e6b#64: BitVec 256),
(0xfffffffffffffffb#64 ++ 0x1a7c65b959a7e3d9#64 ++ 0x000000000000007c#64 ++ 0x07fc41190836a3d0#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject33 : optimized 7 (8-front33.length) front33 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live33 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front33.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front33 (8-front33.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject33] at yes
  contradiction

def cache : List (List W) := [front0, front1, front2, front3, front4, front5, front6, front7, front8, front9, front10, front11, front12, front13, front14, front15, front16, front17, front18, front19, front20, front21, front22, front23, front24, front25, front26, front27, front28, front29, front30, front31, front32, front33]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cache_sound {g : W} (hg : g = goal ∨ g = ~~~goal)
    (ws : List W) (hm : ws ∈ cache) : ¬ live basicOps g 7 ws.toFinset := by
  simp only [cache,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_live0 hg
  · exact no_live1 hg
  · exact no_live2 hg
  · exact no_live3 hg
  · exact no_live4 hg
  · exact no_live5 hg
  · exact no_live6 hg
  · exact no_live7 hg
  · exact no_live8 hg
  · exact no_live9 hg
  · exact no_live10 hg
  · exact no_live11 hg
  · exact no_live12 hg
  · exact no_live13 hg
  · exact no_live14 hg
  · exact no_live15 hg
  · exact no_live16 hg
  · exact no_live17 hg
  · exact no_live18 hg
  · exact no_live19 hg
  · exact no_live20 hg
  · exact no_live21 hg
  · exact no_live22 hg
  · exact no_live23 hg
  · exact no_live24 hg
  · exact no_live25 hg
  · exact no_live26 hg
  · exact no_live27 hg
  · exact no_live28 hg
  · exact no_live29 hg
  · exact no_live30 hg
  · exact no_live31 hg
  · exact no_live32 hg
  · exact no_live33 hg

def next (_ : Nat) (ws : List W) : Bool :=
  if ws.Nodup then !(cache.any (fun front => decide (ws.toFinset = front.toFinset))) else false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem next_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (ws : List W)
    (e : Nat) (hn : ws.Nodup) (h : live basicOps g 7 ws.toFinset) : next e ws = true := by
  by_contra fail
  have bad : cache.any (fun front => decide (ws.toFinset = front.toFinset)) = true := by
    simpa [next, hn] using fail
  obtain ⟨front, hf, heq⟩ := List.any_eq_true.mp bad
  have eq : ws.toFinset = front.toFinset := of_decide_eq_true heq
  rw [eq] at h
  exact cache_sound hg front hf h

def certificateSearch (inputs : List W) : Bool := inputs.sublists.any fun ws =>
  decide (ws.length ≤ 9) && (cuts ws == -1) && probe next (9-ws.length) ws

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    (inputs : List W) (hn : inputs.Nodup) (h : build basicOps g 8 inputs.toFinset) :
    certificateSearch inputs = true := by
  classical
  obtain ⟨s, hs, hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g 8 ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have hp : probe next (9-ws.length) ws = true :=
    probe_complete hg ws next hnd (by omega) hl' (fun w e hn _ h => next_complete hg w e hn h)
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr (List.filter_sublist ..), by
    simp [sz, cuts_full hg hl', hp]⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : certificateSearch samples = false := by
  decide +kernel

namespace Concrete
def bit (k : Fin 256) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

end Concrete

def f (x : Fin 6 → Bool) : Bool :=
  (18444773615720726528 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def adaptedInputs : List W := samples

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_sample : ∀ k : Fin 256,
    f (fun i => (adaptedInputs.getD i.val 0)[k.val]) = goal[k.val] := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_init : ∀ u ∈ adaptedInputs, holds samples.toFinset u := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem positive_lower (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g) (hn : ∀ g ∈ gs, g.op ≠ .not)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    8 < gs.length := by
  by_contra! low
  have evaluate (k : Fin 256) :
      (gs.foldl Concrete.step (adaptedInputs.map (Concrete.bit k))).getD o false = Concrete.bit k goal := by
    let x (i : Fin 6) : Bool := Concrete.bit k (adaptedInputs.getD i.val 0)
    have same : List.ofFn x = adaptedInputs.map (Concrete.bit k) := by
      apply List.ext_getElem
      · rfl
      · intro i hi hj
        have hlt : i < adaptedInputs.length := hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (adaptedInputs.map (Concrete.bit k)) = Concrete.bit k goal
    rw [←same, he]
    exact adapted_sample k
  have run := compile_pos gs o hg hn adaptedInputs samples.toFinset adapted_init evaluate
  have lift {a b : Nat} (h : a ≤ b) (hr : build basicOps goal a samples.toFinset) :
      build basicOps goal b samples.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (certificate_complete (Or.inl rfl) samples (by decide +kernel) (lift low run)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (h : HasCircuitSize 6 f s) : 9 ≤ s := by
  obtain ⟨C,fan,size,computes⟩ := h
  have binary := PEqualNP.Outside.V_meta_108215__k10_aux.Free.binary_lower C.gates C.output fan computes
  have le : PEqualNP.Outside.V_meta_108215__k10_aux.Floor.binaryCost C.gates ≤ C.gates.length := List.length_filter_le ..
  change C.gates.length ≤ s at size
  by_contra! small
  have eq : PEqualNP.Outside.V_meta_108215__k10_aux.Floor.binaryCost C.gates = C.gates.length := by omega
  have allBin : ∀ g ∈ C.gates, PEqualNP.Outside.V_meta_108215__k10_aux.Floor.isBinary g = true := List.length_filter_eq_length_iff.mp eq
  have noNot : ∀ g ∈ C.gates, g.op ≠ .not := by
    intro g hg same
    have bin := allBin g hg
    simp [PEqualNP.Outside.V_meta_108215__k10_aux.Floor.isBinary,same] at bin
  have positive := positive_lower C.gates C.output fan noNot computes
  omega
end PEqualNP.Outside.V_meta_108215__k10_aux.Cofactor

namespace PEqualNP.Outside.V_meta_108215__k10_aux.Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f (x : Fin 7 → Bool) : Bool := (18446743940565564928 * 2 ^ 64 + 18446709851410137088 : Nat).testBit (tableIndex x)
def c : Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.and, [7, 2]⟩,
  ⟨.or, [8, 4]⟩,
  ⟨.or, [7, 2]⟩,
  ⟨.or, [10, 5]⟩,
  ⟨.and, [3, 11]⟩,
  ⟨.or, [12, 4]⟩,
  ⟨.and, [9, 5]⟩,
  ⟨.and, [13, 6]⟩,
  ⟨.or, [14, 15]⟩], 16⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem computes : ∀ x : Fin 7 → Bool, c.eval (List.ofFn x) = f x := by decide +kernel
theorem upper : HasCircuitSize 7 f 10 := by
  refine ⟨c,?_,by decide +kernel,computes⟩
  simp [c,FanInTwo]
end PEqualNP.Outside.V_meta_108215__k10_aux.Upper

namespace PEqualNP.Outside.V_meta_108215__k10_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s' : ℕ, s' + 1 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨s', hs, h'⟩ := gate_elim_one n _ b s hdep' hnc' hg
  refine ⟨s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

end Transfer
end PEqualNP.Outside.V_meta_108215__k10_aux

namespace PEqualNP.Outside.V_meta_108215__k10_aux.Lower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f (x : Fin 7 → Bool) : Bool := (18446743940565564928 * 2 ^ 64 + 18446709851410137088 : Nat).testBit (tableIndex x)
def project : Fin 7 → Fin 6 := ![0,0,1,2,3,4,5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (h : HasCircuitSize 7 f s) : 10 ≤ s := by
  obtain ⟨t,save,step⟩ := PEqualNP.Outside.V_meta_108215__k10_aux.Transfer.one_gate_at 6 f 0 false s
    (by refine ⟨![false,false,true,false,false,true,false],?_⟩; decide +kernel)
    (by refine ⟨(fun _=>false),(fun _=>true),?_⟩; decide +kernel) h
  have rep := PEqualNP.Outside.V_meta_108215__k10_aux.Transfer.relabel_size project _ t step
  have eq : (fun x : Fin 6 → Bool => f (Function.update (x ∘ project) 0 false)) = PEqualNP.Outside.V_meta_108215__k10_aux.Cofactor.f := funext (by decide +kernel)
  rw [eq] at rep
  have base := PEqualNP.Outside.V_meta_108215__k10_aux.Cofactor.lower t rep
  omega
end PEqualNP.Outside.V_meta_108215__k10_aux.Lower

theorem PEqualNP.Outside.V_meta_108215__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18446743940565564928 * 2 ^ 64 + 18446709851410137088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18446743940565564928 * 2 ^ 64 + 18446709851410137088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_108215__k10_aux.Upper.upper,PEqualNP.Outside.V_meta_108215__k10_aux.Lower.lower⟩
