/* Board-game AI worker (hosted version). logic.js is a sibling file.
 * The page tries a Blob worker first (single-file preview), then
 * this file. The message handler is the same as the page's inline
 * aiWorkerMain (kept in sync by hand — it is short).
 *
 * Protocol: page -> worker { state, ms } (state is the plain game
 * state object; ms is the think budget). Worker -> page
 * { type: 'move', action, ms, iterations } or
 * { type: 'error', message }. The worker never touches the DOM.
 */
importScripts('./logic.js');

self.onmessage = function (e) {
  var d = e.data || {};
  var t0 = Date.now();
  try {
    var B = self.KishechkaBoard;
    var a = B.aiExpert(d.state, { ms: d.ms || 2000 });
    self.postMessage({
      type: 'move', action: a,
      ms: Date.now() - t0, iterations: B.expertStats.iterations
    });
  } catch (err) {
    self.postMessage({ type: 'error', message: String(err && err.message || err) });
  }
};
