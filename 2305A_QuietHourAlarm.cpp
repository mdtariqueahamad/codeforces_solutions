#include <iostream>
using namespace std;

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    int t;
    if (!(cin >> t)) return 0;
    while (t--) {
        long long a, d, l, r;
        int k;
        cin >> a >> d >> l >> r >> k;

        long long cur = a;
        long long ans = a;
        for (int i = 0; i < k; ++i) {
            if (l <= cur && cur <= r) {
                cur = r + 1;
            }
            ans = cur;
            cur += d;
        }
        cout << ans << endl;
    }
    return 0;
}