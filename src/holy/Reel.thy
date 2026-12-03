theory Reel
  imports HolyC Remy.Playback
begin

definition admissible ::
  "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool" where
  "admissible magic width height fps frames sound bytes \<longleftrightarrow>
    magic = 827739474 \<and> width = 320 \<and> height = 180 \<and> 0 < fps \<and> 0 < frames \<and> 65536 \<le> sound \<and>
    bytes = 160 + frames * 28800 + sound"

definition pick :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer" where
  "pick fps frames samples = min (samples div 2 * fps div 48000) (frames - 1)"

definition advance :: "integer \<Rightarrow> integer \<Rightarrow> integer" where
  "advance current previous = (current - previous) mod 32"

definition position :: "integer \<Rightarrow> integer \<Rightarrow> integer" where
  "position played left = played * 32768 + 32768 - left"

definition wanted :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool" where
  "wanted chunks played filled \<longleftrightarrow> filled < chunks \<and> filled < played + 31"

definition slot :: "integer \<Rightarrow> integer" where
  "slot filled = filled mod 32"

definition address :: "integer \<Rightarrow> integer" where
  "address filled = filled * 65536"

definition spread :: "integer \<Rightarrow> integer" where
  "spread b = b div 16 * 257 + b mod 16 * 16842752"

definition origin :: "integer \<Rightarrow> integer \<Rightarrow> integer" where
  "origin y d = (60 + 2 * y + d) * 640"

definition louder :: "integer \<Rightarrow> integer" where
  "louder level = max (level - 1) 0"

definition softer :: "integer \<Rightarrow> integer" where
  "softer level = min (level + 1) 31"

definition attenuation :: "integer \<Rightarrow> integer" where
  "attenuation level = (if level = 31 then 32768 else level * 257)"

theorem admissible_safe:
  assumes "admissible magic width height fps frames sound bytes"
  shows "0 < fps" "0 < frames" "1 \<le> sound div 65536" "bytes = 160 + frames * 28800 + sound"
proof -
  show "0 < fps" "0 < frames" "bytes = 160 + frames * 28800 + sound"
    using assms by (auto simp: admissible_def)
  have "65536 \<le> sound" using assms by (simp add: admissible_def)
  then show "1 \<le> sound div 65536"
    using zdiv_mono1[of 65536 "int_of_integer sound" 65536]
    by (simp add: less_eq_integer.rep_eq divide_integer.rep_eq)
qed

theorem pick_frame:
  assumes "0 < frames"
  shows "nat_of_integer (pick (of_nat fps) (of_nat frames) (of_nat samples)) = frame fps frames samples"
proof -
  have "pick (of_nat fps) (of_nat frames) (of_nat samples) = of_nat (frame fps frames samples)"
    using assms
    by (simp add: pick_def frame_def of_nat_min of_nat_div of_nat_mult of_nat_diff)
  then show ?thesis by simp
qed

theorem advance_recovers:
  assumes "step < 32"
  shows "advance (of_nat ((played + step) mod 32)) (of_nat (played mod 32)) = of_nat step"
proof -
  have "int_of_integer (advance (of_nat ((played + step) mod 32)) (of_nat (played mod 32))) = int step"
    using index_recovers[OF assms, of played]
    by (simp add: advance_def minus_integer.rep_eq modulo_integer.rep_eq)
  then show ?thesis
    by (metis int_of_integer_inverse int_of_integer_of_nat)
qed

theorem refill_wanted:
  "refill chunks played filled slots =
    (if wanted (of_nat chunks) (of_nat played) (of_nat filled)
     then refill chunks played (Suc filled) (slots(filled mod 32 := filled))
     else (filled, slots))"
proof -
  have "wanted (of_nat chunks) (of_nat played) (of_nat filled) \<longleftrightarrow>
      filled < chunks \<and> filled < played + 31"
  proof -
    have "of_nat played + 31 = (of_nat (played + 31) :: integer)" by simp
    then show ?thesis by (simp only: wanted_def of_nat_less_iff)
  qed
  then show ?thesis by (subst refill.simps) simp
qed

lemma slot_index: "slot (of_nat filled) = of_nat (filled mod 32)"
  by (simp add: slot_def of_nat_mod)

definition lanes :: "32 word \<Rightarrow> integer" where
  "lanes w = of_nat (lane w 0) + 256 * of_nat (lane w 1) +
    65536 * of_nat (lane w 2) + 16777216 * of_nat (lane w 3)"

lemma spread_table: "list_all (\<lambda>b. spread (of_nat b) = lanes (wide b)) [0..<256]"
  by eval

theorem spread_wide: "b < 256 \<Longrightarrow> spread (of_nat b) = lanes (wide b)"
  using spread_table by (auto simp: list_all_iff)

theorem origin_place:
  "origin (of_nat y) (of_nat d) + of_nat (4 * x + k) = of_nat (place y d x k)"
  by (simp add: origin_def place_def algebra_simps)

theorem volume_bounded:
  assumes "0 \<le> level" "level \<le> 31"
  shows "0 \<le> louder level" "louder level \<le> 31" "0 \<le> softer level" "softer level \<le> 31"
  using assms by (auto simp: louder_def softer_def max_def min_def)

theorem volume_silent: "attenuation 31 = 32768"
  by (simp add: attenuation_def)

export_code admissible pick advance position wanted slot address spread origin louder softer attenuation
  in HolyC module_name Reel file_prefix reel

end
