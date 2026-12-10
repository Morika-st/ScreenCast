plugins {
    id("com.android.application")
    id("org.jetbrains.kotlin.android")
}

android {
    namespace = "com.screencast.tv"
    compileSdk = 34

    defaultConfig {
        applicationId = "com.screencast.tv"
        minSdk = 21
        targetSdk = 34
        versionCode = 1
        versionName = "1.0"
    }

    buildTypes {
        release {
            // Подписываем отладочным ключом, чтобы APK можно было установить сразу
            signingConfig = signingConfigs.getByName("debug")
            isMinifyEnabled = false
        }
    }
    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }
    kotlinOptions { jvmTarget = "17" }
}

dependencies {
    // Видеоплеер: умеет H.264 и H.265 в потоке MPEG-TS, 4K и 60 кадров/с
    implementation("androidx.media3:media3-exoplayer:1.3.1")
}
