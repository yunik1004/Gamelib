# 폐관 후의 바다 진행 검사

67단계의 진행 모델에서 230개 상태를 검사했다. 이 중 추격 실패 상태는 15개다. [모델의 가정과 검증 범위](Aquarium.md)를 함께 참조한다.

## 선택별 결말

오답과 실패가 없는 경로에 이어 모든 퍼즐에서 한 번씩 오답을 내고 모든 추격에서 한 번씩 실패한 경로를 검사한다.

| 극장 | 심해관 | 검역 | 신뢰 | 최종 행동 | 결말 | 일반 / 재시도 전이 수 |
|---|---|---|---:|---|---|---:|
| 안전 | 안전 | 안전 | 0 | 떠남 | 마지막 관람객 | 67 / 89 |
| 안전 | 안전 | 안전 | 0 | 돌아감 | 마지막 관람객 | 67 / 89 |
| 안전 | 안전 | 도움 | 1 | 떠남 | 마지막 관람객 | 67 / 89 |
| 안전 | 안전 | 도움 | 1 | 돌아감 | 마지막 관람객 | 67 / 89 |
| 안전 | 도움 | 안전 | 1 | 떠남 | 마지막 관람객 | 67 / 89 |
| 안전 | 도움 | 안전 | 1 | 돌아감 | 마지막 관람객 | 67 / 89 |
| 안전 | 도움 | 도움 | 2 | 떠남 | 마지막 관람객 | 67 / 89 |
| 안전 | 도움 | 도움 | 2 | 돌아감 | 함께 나가는 아침 | 67 / 89 |
| 도움 | 안전 | 안전 | 1 | 떠남 | 마지막 관람객 | 67 / 89 |
| 도움 | 안전 | 안전 | 1 | 돌아감 | 마지막 관람객 | 67 / 89 |
| 도움 | 안전 | 도움 | 2 | 떠남 | 마지막 관람객 | 67 / 89 |
| 도움 | 안전 | 도움 | 2 | 돌아감 | 함께 나가는 아침 | 67 / 89 |
| 도움 | 도움 | 안전 | 2 | 떠남 | 마지막 관람객 | 67 / 89 |
| 도움 | 도움 | 안전 | 2 | 돌아감 | 함께 나가는 아침 | 67 / 89 |
| 도움 | 도움 | 도움 | 3 | 떠남 | 마지막 관람객 | 67 / 89 |
| 도움 | 도움 | 도움 | 3 | 돌아감 | 함께 나가는 아침 | 67 / 89 |

## 진행 순서와 선행 조건

표에는 진행 모델에서 명시한 선행 사실과 복구 앵커를 표시한다. 구역 전환과 추격 경로의 문 조건은 [지도 모듈](../examples/Aquarium/World.lean)에서 추가로 검사한다.

| 순서 | 진행 사건 | 선행 사실 | 체크포인트 |
|---:|---|---|---|
| 1 | `zone_lobby` |  |  |
| 2 | `scene_opening` |  |  |
| 3 | `save_keychain` |  |  |
| 4 | `clue_lobby_map` |  |  |
| 5 | `clue_lobby_tank` |  |  |
| 6 | `puz_lobby_map` | save_keychain, clue_lobby_map, clue_lobby_tank | cp_puz_lobby_map |
| 7 | `scene_shift` |  |  |
| 8 | `scene_name_tank` |  |  |
| 9 | `scene_first_safe` |  |  |
| 10 | `zone_tropical` |  |  |
| 11 | `scene_tropical_entry` |  |  |
| 12 | `scene_meet` |  |  |
| 13 | `clue_feed_tape` |  |  |
| 14 | `clue_eel_reflect` |  |  |
| 15 | `clue_exit_red` |  |  |
| 16 | `puz_feed_chart` | clue_feed_tape | cp_puz_feed_chart |
| 17 | `puz_daynight_label` | clue_feed_tape, clue_eel_reflect | cp_puz_daynight_label |
| 18 | `puz_filter_coop` | puz_feed_chart, scene_meet | cp_puz_filter_coop |
| 19 | `device_filter` | puz_filter_coop |  |
| 20 | `chase_eel` | device_filter | cp_chase_eel |
| 21 | `zone_jelly` |  |  |
| 22 | `scene_jelly_entry` |  |  |
| 23 | `clue_jelly_cycle` |  |  |
| 24 | `puz_light_cycle` | clue_jelly_cycle | cp_puz_light_cycle |
| 25 | `clue_jelly_light` |  |  |
| 26 | `puz_jelly_lure` | clue_jelly_light, puz_light_cycle | cp_puz_jelly_lure |
| 27 | `clue_dark_route` |  |  |
| 28 | `scene_choice_jelly` |  |  |
| 29 | `choice_jelly` |  |  |
| 30 | `puz_generator_coop` | puz_jelly_lure | cp_puz_generator_coop |
| 31 | `device_dimmer` | puz_generator_coop |  |
| 32 | `chase_jelly` | device_dimmer | cp_chase_jelly |
| 33 | `scene_safe_jelly` |  |  |
| 34 | `zone_deep` |  |  |
| 35 | `clue_benthic_drain` |  |  |
| 36 | `clue_crab_holder` |  |  |
| 37 | `scene_label_reveal` |  |  |
| 38 | `clue_glow_wrong` |  |  |
| 39 | `puz_biolume_label` | clue_benthic_drain, clue_glow_wrong | cp_puz_biolume_label |
| 40 | `puz_benthic_label` | clue_benthic_drain, clue_crab_holder | cp_puz_benthic_label |
| 41 | `scene_choice_deep` |  |  |
| 42 | `choice_deep` |  |  |
| 43 | `chase_crab` | puz_biolume_label, puz_benthic_label | cp_chase_crab |
| 44 | `puz_drain_pump` | chase_crab | cp_puz_drain_pump |
| 45 | `device_pump` | puz_drain_pump |  |
| 46 | `scene_safe_deep` |  |  |
| 47 | `zone_quarantine` |  |  |
| 48 | `clue_import_log` |  |  |
| 49 | `puz_import_record` | clue_import_log | cp_puz_import_record |
| 50 | `scene_camera_truth` |  |  |
| 51 | `puz_isolation_label` | puz_import_record, clue_glow_wrong | cp_puz_isolation_label |
| 52 | `clue_valve_pair` |  |  |
| 53 | `puz_shutter` | puz_isolation_label, clue_valve_pair | cp_puz_shutter |
| 54 | `scene_choice_quarantine` |  |  |
| 55 | `choice_quarantine` |  |  |
| 56 | `puz_valves` | puz_isolation_label | cp_puz_valves |
| 57 | `device_shutter` | puz_valves |  |
| 58 | `scene_safe_quarantine` |  |  |
| 59 | `zone_grandtank` |  |  |
| 60 | `scene_grand_entry` |  |  |
| 61 | `clue_grand_route` |  |  |
| 62 | `scene_broadcast_names` |  |  |
| 63 | `chase_shark` | device_filter, device_dimmer, device_pump, device_shutter | cp_chase_shark |
| 64 | `device_controller` | chase_shark, device_filter, device_dimmer, device_pump, device_shutter |  |
| 65 | `scene_control_broadcast` |  |  |
| 66 | `scene_final_label` |  |  |
| 67 | `choice_final` | scene_final_label, device_controller |  |
